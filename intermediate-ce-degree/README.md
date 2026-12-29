# An intermediate c.e. degree from the finite cumulative hierarchy

自然な中間c.e.チューリング次数は Yuya Uezato さんによって発見され，2026年12月25日に[公表](https://hexagonmath.org/2612.07767v1)されました．自分の理解のため，**中間性の成り立つ理由が完全に明快な**自然なc.e.チューリング次数が欲しかったため，ここでは別種の自然な中間c.e.チューリング次数を作っています．

有限累積階層から得られる中間 c.e. 次数についての定理の、Lean 4 による形式化です。

有限累積階層の偶数階 V_(2n) を、量化深さ 2q の論理式で区別できないもの同士が量化深さ 2q+1 レベルでいくつのタイプに分かれるかという問題を扱います。この問題の答えの集合 `Split` は c.e. で、その Turing 次数は **0** と **0′** の真に間にあり、さらに superlow ですが、*K*-trivial ではありません。

> **証明はすべて ChatGPT Astra 6.3 が見つけました。Lean コード(形式化と証明)も Astra 6.3 が生成したものです。**
> ChatGPT Astra 6.3 found all of the proofs. It also generated the Lean code (formalization and proofs).

## 構成

| フォルダ | 内容 |
| --- | --- |
| [lean/](lean/) | Lean 4 / mathlib による形式化。読み方と検証の手順は [lean/README.md](lean/README.md) |

## Lean のビルド

このフォルダで次を実行します。

```sh
cd lean
lake exe cache get
lake build
```
