#!/usr/bin/env python3
"""Fail-closed audit of the generated extraction against the named boundary allowlist.

Three rejections, each independent of the others:

1. `sorry` or `admit` anywhere in the file. Never allowed, listed or not.
2. `axiom` whose name is not in the allowlist file. A new unmodeled external is an unmodeled
   external.
3. An allowlisted name with no declaration in the file. The allowlist is exact in both
   directions: a permission that no longer applies is a stale claim about the cone and is a
   failure until the entry is removed.

`sorryAx` reaches this check as a named `axiom` and not as the token `sorry`, which is why
rule 1 is a token scan and rule 2 is a declaration scan; both are required.

The allowlist is a data file, not a literal here, so the reason each item is admitted is read
next to the name it admits.

Crate renames. Aeneas derives the Lean name of an external from the name Charon gives the crate.
When the same crate is reached twice under different dependencies, Charon disambiguates with a
`#<n>` suffix and the Lean axiom is `<name>_<n>.*` (the five `libc` externals are `libc_1.*` when
`libc` enters the closure both as the crate dependency and as the `proof/extract` dev-dependency).
The suffix is a property of cargo's graph in the extract unit, not of the admitted operation, so
the audit compares an allowlist name (`libc.*`) against the generated name with only the suffix
removed, never against a re-spelled name: a re-spelled axiom is a new unmodeled external. Two
generated names for the same operation (`libc_1.unix.mmap` and `libc_2.unix.mmap`) are a refusal:
one allowlist entry admits one crate.

Usage: audit-extraction.py GENERATED_LEAN ALLOWLIST_TSV
LEAN == '-' reads the generated file from stdin, after the whole-text token scan.

       audit-extraction.py --renamed-crates GENERATED_LEAN
prints the crate of every declared axiom whose first path component carries a rename suffix
(`libc_1.unix.mmap` and `libc#1::unix::mmap` both are `libc`), one per line, sorted. `regen.sh
--check` removes `<crate>_<n>` and `<crate>#<n>` from that generation with `sed` in place, which
keeps the diff's line alignment, and then audits and diffs the rewritten file. A crate the
allowlist does not name keeps its suffix and is refused as unlisted.
"""
import re
import sys

# Same token shape the previous shell `audit()` used: a whole-word `axiom`/`sorry`/`admit`
# preceded by start-of-line or whitespace and followed by whitespace or end-of-line.
TOKEN = re.compile(r"(^|\s)(sorry|admit)(\s|$)")
AXIOM_LINE = re.compile(r"^axiom\s+(\S+)")
AXIOM_BARE = re.compile(r"^axiom\s*$")
CONT = re.compile(r"^\s+(\S+)")
# The crate-rename suffix Charon adds: `libc_1` is the second crate named `libc` in the unit.
RENAME = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)_([0-9]+)(?=\.|$)")


def canonical(name):
    """`libc_1.unix.mmap` -> `libc.unix.mmap`; every other name is unchanged."""
    m = RENAME.match(name)
    return m.group(1) + name[m.end():] if m else name


def read_allowlist(path):
    """Return {name: reason}, rejecting a malformed line or a duplicate name."""
    allowed = {}
    with open(path, "rb") as fh:
        raw_bytes = fh.read()
    # The format is line-oriented, one entry per line. Without a final newline an appended entry
    # concatenates onto the previous reason and parses as a longer reason for a live name, which a
    # name/reason split cannot detect. Require the newline instead of guessing.
    if not raw_bytes.strip():
        sys.exit(f"allowlist {path}: no entries; an empty allowlist is not a policy")
    if not raw_bytes.endswith(b"\n"):
        sys.exit(f"allowlist {path}: missing final newline; the format is one entry per line")
    for lineno, raw in enumerate(raw_bytes.decode().split("\n"), start=1):
        if not raw.strip() or raw.lstrip().startswith("#"):
            continue
        if "\t" not in raw:
            sys.exit(f"allowlist {path}:{lineno}: expected <name><TAB><reason>")
        name, reason = raw.split("\t", 1)
        name, reason = name.strip(), reason.strip()
        if not name or not reason:
            sys.exit(f"allowlist {path}:{lineno}: empty name or empty reason")
        if name in allowed:
            sys.exit(f"allowlist {path}:{lineno}: duplicate entry {name}")
        allowed[name] = reason
    if not allowed:
        sys.exit(f"allowlist {path}: no entries; an empty allowlist is not a policy")
    return allowed


# The two spellings of a crate-rename suffix: the Lean crate name (`libc_1`) and the Rust path
# segment (`libc#1`). `regen.sh` applies the removal in place; the audit's `canonical` reads the
# Lean spelling of each declared name.
SUFFIX_LEAN = re.compile(r"^([A-Za-z][A-Za-z0-9]*)_[0-9]+$")
SUFFIX_RUST = re.compile(r"^([A-Za-z][A-Za-z0-9]*)#[0-9]+$")


def crate_of(name):
    """`libc_1.unix.mmap` -> `libc`, `libc#1::unix::mmap` -> `libc`; else None."""
    head = re.split(r"[.:]", name, maxsplit=1)[0]
    m = SUFFIX_LEAN.match(head) or SUFFIX_RUST.match(head)
    return m.group(1) if m else None


def renamed_crates(path):
    """Print each crate whose declared axiom carries a rename suffix; nothing when there is none."""
    if path == "-":
        text = sys.stdin.buffer.read().decode("utf-8", "surrogateescape")
    else:
        with open(path, encoding="utf-8", errors="surrogateescape") as fh:
            text = fh.read()
    crates = {c for c in (crate_of(n) for n in declared_axioms(text.split("\n"))) if c}
    for crate in sorted(crates):
        print(crate)
    return 0


def declared_axioms(lines):
    """Axiom names declared in the file, including the `axiom` / indented-name two-line form."""
    names = []
    for i, line in enumerate(lines):
        stripped = line.strip()
        m = AXIOM_LINE.match(stripped)
        if m:
            names.append(m.group(1))
            continue
        if AXIOM_BARE.match(stripped) and i + 1 < len(lines):
            n = CONT.match(lines[i + 1])
            if n:
                names.append(n.group(1))
    return names


def main(lean_path, allowlist_path):
    allowed = read_allowlist(allowlist_path)
    if lean_path == "-":
        raw = sys.stdin.buffer.read()
        # The token scan reads the bytes as written, independent of the decoding policy below.
        text = raw.decode("utf-8", "surrogateescape")
    else:
        with open(lean_path, encoding="utf-8", errors="surrogateescape") as fh:
            text = fh.read()

    failures = []

    for lineno, line in enumerate(text.split("\n"), start=1):
        m = TOKEN.search(line)
        if m:
            failures.append(f"{lean_path}:{lineno}: `sorry`/`admit` is never admissible: {line.strip()}")

    # One allowlist entry admits one crate and one operation apiece, so a name is matched after the
    # rename suffix is removed; two declared names that reduce to one entry are refused below.
    declared = declared_axioms(text.split("\n"))
    by_canonical = {}
    for name in declared:
        by_canonical.setdefault(canonical(name), []).append(name)
    allowed_by_canonical = {}
    for name in allowed:
        key = canonical(name)
        if key in allowed_by_canonical:
            failures.append(f"allowlist {allowlist_path}: {name} and {allowed_by_canonical[key]} "
                            f"name one crate after the rename suffix is removed")
            continue
        allowed_by_canonical[key] = name
    for key, names in sorted(by_canonical.items()):
        if len(names) > 1 and key in allowed_by_canonical:
            failures.append(f"{lean_path}: {', '.join(names)} name one crate after the rename suffix "
                            f"is removed; one allowlist entry admits one crate")
    for name in declared:
        if canonical(name) not in allowed_by_canonical:
            failures.append(f"{lean_path}: unlisted axiom, unmodeled external: {name}")

    for name in sorted(allowed):
        if canonical(name) not in by_canonical:
            failures.append(
                f"{allowlist_path}: admitted boundary axiom absent from the extraction: {name}"
            )

    if failures:
        for f in failures:
            print(f, file=sys.stderr)
        print(
            f"audit-extraction: {lean_path} REJECTED "
            f"({len(declared)} axiom(s) declared, {len(allowed)} boundary item(s) admitted)",
            file=sys.stderr,
        )
        return 1

    admitted = sorted(n for n in declared if canonical(n) in allowed_by_canonical)
    print(f"audit-extraction: {lean_path}: no sorry/admit; 0 unlisted axioms")
    print(f"audit-extraction: boundary items admitted ({len(admitted)}): {admitted}")
    for name in admitted:
        print(f"audit-extraction:   {name}: {allowed[allowed_by_canonical[canonical(name)]]}")
    unused = sorted(set(allowed) - {allowed_by_canonical[c] for c in by_canonical})
    if unused:
        print(f"audit-extraction: WARNING allowlist entries not declared: {unused}")
    return 0


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--renamed-crates":
        sys.exit(renamed_crates(sys.argv[2]))
    if len(sys.argv) != 3:
        print("usage: audit-extraction.py GENERATED_LEAN|- ALLOWLIST_TSV", file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv[1], sys.argv[2]))
