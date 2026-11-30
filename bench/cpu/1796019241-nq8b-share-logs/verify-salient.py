#!/usr/bin/env python3
"""Check what the salient plane carries and what the rank trim leaves untouched.

For every layer the source's `s_pre` is zero at the salient input columns, so the factor
`U·V` contributes nothing there and the sparse f16 plane is the only carrier. The rank trim
therefore writes the same sparse values; this script asserts both facts across all sections.
"""
import mmap
import struct
import sys

import numpy as np


def parse(path):
    f = open(path, "rb")
    mm = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
    version, header_bytes, layers, kinds, linears, _ = struct.unpack_from("<6I", mm, 8)
    at = 32
    sections = []
    for i in range(linears):
        layer, kind, out, inn, rank, uw, vw, k, res, group = struct.unpack_from("<10I", mm, at)
        at += 40
        payload = {"u": (at, out * uw * 4)}
        at += payload["u"][1]
        if group == 0:
            for name, length in (("v", rank * vw * 4), ("pre", inn * 2), ("mid", rank * 2)):
                payload[name] = (at, length)
                at += length
        payload["post"] = (at, out * 2)
        at += payload["post"][1]
        if group == 0:
            payload["idx"] = (at, k * 4)
            at += payload["idx"][1]
        payload["sal"] = (at, out * k * 2)
        at += payload["sal"][1]
        sections.append({"i": i, "layer": layer, "kind": kind, "out": out, "inn": inn,
                         "rank": rank, "u_words": uw, "v_words": vw, "k": k, "group": group,
                         "payload": payload})
    if at != len(mm):
        raise SystemExit(f"{path}: {len(mm) - at} trailing bytes")
    return {"mm": mm, "sections": sections}


def plane(pack, s, name):
    off, length = s["payload"][name]
    return pack["mm"][off:off + length]


def main():
    if len(sys.argv) != 3:
        raise SystemExit("usage: verify-salient.py <k33.nqp> <r64.nqp>")
    full, cut = parse(sys.argv[1]), parse(sys.argv[2])
    bad = 0
    zero_checks = same = 0
    heads = {}
    for a, b in zip(full["sections"], cut["sections"]):
        head = heads.get(a["layer"]) if a["group"] else a
        if a["group"] == 0:
            heads[a["layer"]] = a
        pre = np.frombuffer(plane(full, head, "pre"), "<f2").astype(np.float32)
        idx = np.frombuffer(plane(full, head, "idx"), "<u4").astype(np.int64)
        if np.any(pre[idx] != 0):
            print(f"section {a['i']}: s_pre is not zero at a salient column")
            bad += 1
        zero_checks += 1
        if a["k"] != b["k"] or a["k"] == 0:
            print(f"section {a['i']}: k {a['k']} -> {b['k']}")
            bad += 1
        if a["rank"] - b["rank"] != 64:
            print(f"section {a['i']}: rank {a['rank']} -> {b['rank']}")
            bad += 1
        if plane(full, a, "sal") != plane(cut, b, "sal"):
            print(f"section {a['i']}: salient values differ")
            bad += 1
        same += 1
    print(f"{zero_checks} sections: s_pre zero at every salient column; {same} sparse planes equal; "
          f"every rank lower by 64")
    raise SystemExit(0 if bad == 0 else 1)


if __name__ == "__main__":
    main()
