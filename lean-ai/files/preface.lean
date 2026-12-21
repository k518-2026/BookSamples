import Mathlib
-- 『AI に証明を書かせて、Lean で確かめる』はじめに
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）
namespace Preface

-- 左の罫が青いコードは、そのまま Lean に貼れば通る
example : 2 + 3 = 5 := by norm_num

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
-- 左の罫が赤いコードは、わざとまちがえてある
example : 2 + 3 = 6 := by norm_num
-/

end Preface
