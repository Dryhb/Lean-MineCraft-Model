# model.json schema

One JSON object per model folder (`ai/engines/<version>/<model>/model.json`). All fields required
(use `[]` / `null` when empty). Checked by `ai/tools/make_engines_page.py`.

| field | type | meaning |
|---|---|---|
| `id` | string | unique id, `<version folder>/<model folder>`, e.g. `MC26.3/Core_slimestone` |
| `version` | string | game version, e.g. `"26.3"` (must match the folder `MC<version>`) |
| `name` | string | display name |
| `status` | `"working"` \| `"in progress"` \| `"planned"` | |
| `summary` | string | 1-3 sentences: what it simulates, what it is for |
| `blocks` | list of strings | supported block ids (Minecraft ids, e.g. `sticky_piston`) |
| `features` | list of `{name, supported, note}` | `supported` = `true` \| `false` \| `"partial"`; `note` string (may be "") |
| `limits` | list of strings | assumptions, out-of-scope items, fixed capacities |
| `entry_points` | list of `{name, description}` | binaries / drivers, one line each |
| `validation` | list of strings | what it was checked against and the result |
| `java_refs` | string | how code lines map to the decompiled Java, and the status of that mapping |
| `files` | list of strings | main source files, relative to the model folder |
| `derived_from` | string or null | id of the model this one was derived from |
| `updated` | string | ISO date `YYYY-MM-DD` |
