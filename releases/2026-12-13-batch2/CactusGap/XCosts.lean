module
public import GapTools

@[expose] public section
namespace CGap

def bySide : Side → ℕ → ℕ → ℕ → ℕ
| .lit, a, _, _ => a
| .dark, _, a, _ => a
| .fixed, _, _, a => a

def Hue.loss : Hue → Side → Side → ℕ
| .h0 => fun l r => bySide l (bySide r 0 0 0) (bySide r 0 0 0) (bySide r 0 0 0)
| .h1 => fun l r => bySide l (bySide r 0 1 1) (bySide r 1 1 1) (bySide r 1 1 1)
| .h2 => fun l r => bySide l (bySide r 0 0 1) (bySide r 0 1 1) (bySide r 1 1 1)
| .h3 => fun l r => bySide l (bySide r 0 0 1) (bySide r 0 0 1) (bySide r 1 1 1)
| .h4 => fun l r => bySide l (bySide r 0 1 1) (bySide r 0 1 1) (bySide r 0 1 1)
| .h5 => fun l r => bySide l (bySide r 0 0 1) (bySide r 0 0 1) (bySide r 0 0 1)
| .h6 => fun l r => bySide l (bySide r 0 0 0) (bySide r 1 1 1) (bySide r 1 1 1)
| .h7 => fun l r => bySide l (bySide r 0 0 0) (bySide r 0 1 1) (bySide r 0 1 1)
| .h8 => fun l r => bySide l (bySide r 0 0 0) (bySide r 0 0 1) (bySide r 0 0 1)
| .h9 => fun l r => bySide l (bySide r 0 0 0) (bySide r 0 0 0) (bySide r 1 1 1)
| .h10 => fun l r => bySide l (bySide r 0 0 0) (bySide r 0 0 0) (bySide r 0 1 1)
| .h11 => fun l r => bySide l (bySide r 0 1 1) (bySide r 1 1 1) (bySide r 1 1 2)
| .h12 => fun l r => bySide l (bySide r 0 0 1) (bySide r 1 1 1) (bySide r 1 1 2)
| .h13 => fun l r => bySide l (bySide r 0 1 1) (bySide r 0 1 1) (bySide r 1 1 2)
| .h14 => fun l r => bySide l (bySide r 0 0 1) (bySide r 0 0 1) (bySide r 1 1 2)
| .h15 => fun l r => bySide l (bySide r 0 1 1) (bySide r 1 2 2) (bySide r 1 2 2)
| .h16 => fun l r => bySide l (bySide r 0 0 1) (bySide r 1 1 2) (bySide r 1 1 2)
| .h17 => fun l r => bySide l (bySide r 0 0 1) (bySide r 1 1 1) (bySide r 1 1 1)
| .h18 => fun l r => bySide l (bySide r 0 0 1) (bySide r 0 1 1) (bySide r 0 1 1)
| .h19 => fun l r => bySide l (bySide r 0 1 1) (bySide r 0 1 1) (bySide r 1 2 2)
| .h20 => fun l r => bySide l (bySide r 0 1 1) (bySide r 0 1 1) (bySide r 1 1 1)
| .h21 => fun l r => bySide l (bySide r 0 0 0) (bySide r 0 1 1) (bySide r 1 1 1)
| .h22 => fun l r => bySide l (bySide r 0 0 0) (bySide r 0 0 1) (bySide r 0 1 1)
| .h23 => fun l r => bySide l (bySide r 0 1 1) (bySide r 1 1 2) (bySide r 1 2 2)
| .h24 => fun l r => bySide l (bySide r 0 0 0) (bySide r 0 0 0) (bySide r 0 0 1)
| .h25 => fun l r => bySide l (bySide r 0 1 1) (bySide r 1 1 2) (bySide r 1 1 2)
| .h26 => fun l r => bySide l (bySide r 0 1 1) (bySide r 1 1 1) (bySide r 1 2 2)
| .h27 => fun l r => bySide l (bySide r 0 0 0) (bySide r 0 0 1) (bySide r 1 1 1)
| .h28 => fun l r => bySide l (bySide r 0 0 1) (bySide r 0 0 1) (bySide r 0 1 1)
| .h29 => fun l r => bySide l (bySide r 0 0 1) (bySide r 0 1 1) (bySide r 1 1 2)

def Hue.pay2 : Hue → ℕ
| .h0 => 0
| .h1 => 1
| .h2 => 1
| .h3 => 1
| .h4 => 1
| .h5 => 1
| .h6 => 1
| .h7 => 0
| .h8 => 0
| .h9 => 1
| .h10 => 0
| .h11 => 2
| .h12 => 2
| .h13 => 2
| .h14 => 2
| .h15 => 2
| .h16 => 2
| .h17 => 1
| .h18 => 1
| .h19 => 2
| .h20 => 1
| .h21 => 1
| .h22 => 1
| .h23 => 3
| .h24 => 0
| .h25 => 2
| .h26 => 2
| .h27 => 1
| .h28 => 1
| .h29 => 2

def Hue.pay3 : Hue → ℕ
| .h0 => 0
| .h1 => 2
| .h2 => 1
| .h3 => 1
| .h4 => 2
| .h5 => 1
| .h6 => 2
| .h7 => 1
| .h8 => 0
| .h9 => 1
| .h10 => 0
| .h11 => 2
| .h12 => 2
| .h13 => 2
| .h14 => 2
| .h15 => 4
| .h16 => 3
| .h17 => 2
| .h18 => 1
| .h19 => 3
| .h20 => 2
| .h21 => 1
| .h22 => 0
| .h23 => 3
| .h24 => 0
| .h25 => 3
| .h26 => 3
| .h27 => 1
| .h28 => 1
| .h29 => 2

def Hue.pay4 : Hue → ℕ
| .h0 => 0
| .h1 => 3
| .h2 => 2
| .h3 => 1
| .h4 => 3
| .h5 => 1
| .h6 => 3
| .h7 => 2
| .h8 => 0
| .h9 => 1
| .h10 => 0
| .h11 => 4
| .h12 => 3
| .h13 => 3
| .h14 => 2
| .h15 => 6
| .h16 => 4
| .h17 => 3
| .h18 => 2
| .h19 => 4
| .h20 => 3
| .h21 => 2
| .h22 => 2
| .h23 => 5
| .h24 => 0
| .h25 => 5
| .h26 => 5
| .h27 => 2
| .h28 => 2
| .h29 => 4

def Hue.paySlope : Hue → ℕ
| .h0 => 0
| .h1 => 1
| .h2 => 1
| .h3 => 0
| .h4 => 1
| .h5 => 0
| .h6 => 1
| .h7 => 1
| .h8 => 0
| .h9 => 0
| .h10 => 0
| .h11 => 2
| .h12 => 1
| .h13 => 1
| .h14 => 0
| .h15 => 2
| .h16 => 1
| .h17 => 1
| .h18 => 1
| .h19 => 1
| .h20 => 1
| .h21 => 1
| .h22 => 2
| .h23 => 2
| .h24 => 0
| .h25 => 2
| .h26 => 2
| .h27 => 1
| .h28 => 1
| .h29 => 2

end CGap
