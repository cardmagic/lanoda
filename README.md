# lanoda

A minimal checker for small Lean 4 NDJSON 3.1.0 exports, written in
[Lucash](https://github.com/cardmagic/lucash) with gradual typing.
The parser currently checks structural references. Proof checking is in development.

Run `lv sync`, `lsc --level strong mod.lsh bin/*.lsh src/*.lsh tests/*.lsh`
and `lvx lest tests` with Lucash 0.5.0.
