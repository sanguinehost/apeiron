# nq-serve

An OpenAI-compatible `/v1/chat/completions` endpoint over the `nous` engine. It is the embedding
application's listener, so the `nous` crate keeps its rule that `src/` and `examples/` open no
socket (`../../SECURITY.md`, "No network listener").

This crate is a sibling workspace, not a member of the root workspace: `cargo test --workspace`
at the repository root does not build it, and it has its own `Cargo.lock` and `target/`.

## Build

```sh
cd nous/serve
cargo build --release
```

## Run

```sh
./target/release/nq-serve \
  --model <model.gguf> \
  --threads 4 \
  --bind 127.0.0.1:8080 --model-name local-model \
  --max-tokens 128
```

The GGUF carries its own tokenizer (`tokenizer.ggml.*`) and chat template
(`tokenizer.chat_template`); `--tokenizer` and `--chat-template` are overrides for a skeleton that
carries neither.

`--context N` reserves at least N KV positions for each request; a value above the checkpoint's
declared `*.context_length` is refused at startup, and a request whose prompt plus output exceeds
the declaration gets HTTP 400. The state is allocated per request and released when the turn ends,
so this is the dial for measuring a turn with the full context resident, not a persistent
server-side cache.

`--kv-carrier i8` is the serving default: one signed code per component and one binary32 scale per
row, smaller than `f32` (the scale is 4 B per row, so the ratio is not exactly 4×). `f16` is the
half-width, unquantised alternative. `--kv-file` implements only `q32`/`f32` today and refuses
`i8`/`f16`. The flag sets `APEIRON_KV_CARRIER` before the first allocation and overrides the
environment.

A published NanoQuant GGUF (`arelath/*-nanoquant-GGUF`) stores its factors inline and has no dense
projection tensors. Import it once, then serve the GGUF/pack pair:

```sh
cargo run -p nous --release --locked --example nq_import -- model.gguf model.nqp
./target/release/nq-serve \
  --model skeleton.gguf --pack model.nqp \
  --bind 127.0.0.1:8080 --model-name local-nq \
  --max-tokens 64 --threads 4
```

The model pair is mapped read-only; the file-backed pages are reclaimable. `q8act` builds its
per-tensor `F16` tiles on the first multi-column prefill, so a run that follows only the one-token
warmup pays that build on its first request; raise the warmup prompt if the first request must not.

## Client

```sh
curl -s http://127.0.0.1:8080/v1/chat/completions \
  -H 'Content-Type: application/json' -d '{
    "model": "local-model",
    "messages": [
      {"role": "system", "content": "Reply in one short sentence."},
      {"role": "user", "content": "What is 17 times 23?"}],
    "max_tokens": 48, "stop": ["\n"]}'
```

`stop` is per request and is held out of both the JSON body and the SSE stream. The answer is the
standard `chat.completion` object, so any OpenAI client points at `http://127.0.0.1:8080/v1` with a
non-empty model id.

## Routes and domain

| route | answer |
|---|---|
| `POST /v1/chat/completions` | greedy completion; `stream` selects SSE or one JSON body |
| `GET /v1/models` | the served id |
| `GET /v1/models/{id}` | the model object, or 404 |
| `GET /health` | `ok` |
| `OPTIONS *` | CORS preflight, 204 |

- The prompt is the checkpoint's own `tokenizer.chat_template`, read from the GGUF (or the
  tokenizer JSON, or `--chat-template FILE`) and rendered with minijinja; the BOS and EOS strings
  are the checkpoint's own tokens. There is no per-family template flag. The unit tests render
  ChatML, Qwen3, Llama 3 and Mistral shapes; Qwen2.5 and Qwen3 are served here.
- Greedy only. `temperature` and `top_p` are accepted and ignored; `stop` is honoured and is held
  out of both the JSON body and the SSE stream; `tools` are folded into a leading system message as
  a text block and the server never emits a tool call. Message roles are `system`, `developer`,
  `user`, `assistant` and `tool`; another role is a 400.
- `n`, `seed`, `response_format`, `tool_choice`, the penalties, `logprobs` and `stream_options` are
  ignored: the response is one choice, greedy, without log probabilities. `max_tokens: 0` is a 400,
  and a request ceiling above `--max-tokens` is capped by the flag.
- One request is decoded at a time, on the thread that accepted it.
- The output ceiling is `min(request max_tokens, --max-tokens)` because the KV state is allocated
  for prompt + output up front. The default is 256.
- Prompt + output must fit the checkpoint's declared `*.context_length`; a request above it is a
  400 before headers. A post-header engine failure is a 500 when not streaming and an SSE
  `engine_error` frame plus `[DONE]` when streaming.
- No authentication and no TLS. The default bind is `127.0.0.1`. Binding a wider address exposes
  an unauthenticated text generator to that network; do not do it without a proxy that adds both.
- `--threads N` sets the engine's CPU pool. `--think` sets `enable_thinking` in the template
  context for the checkpoints that read it.
