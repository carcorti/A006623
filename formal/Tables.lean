import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Rect623

abbrev Block := List Nat
-- Vertices and double positions each use labels 0 through 5. Only vertices are permuted.
def V := List.range 6

def choose : Nat → List Nat → List Block
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, i::is => (choose k is).map (i :: ·) ++ choose (k+1) is

def sub (x y : Block) := x.all fun i => y.contains i
def comp (x : Block) := V.filter fun i => !x.contains i
def edges (d : List Block) (x : Block) := (d.filter (fun e => sub e x)).length
def A := [[0,1],[0,5],[1,2],[2,3],[3,4],[4,5]]
def B := [[0,1],[0,3],[1,2],[2,3],[4,5],[4,5]]
def C := [[0,1],[0,1],[2,3],[2,3],[4,5],[4,5]]

def reps (d : List Block) := (choose 3 V).filter fun x =>
  x.contains 0 && edges d x < 2

def box : List Nat → List Block
  | [] => [[]]
  | n::ns => (List.range (n+1)).flatMap fun i => (box ns).map (i :: ·)

def solutions (d : List Block) :=
  let X := reps d
  (box (X.map fun x => 2 - edges d x)).filter fun a =>
    a.sum == 4 && V.tail.all fun i =>
      ((X.zip a).map fun z => if z.1.contains i then z.2 else 0).sum +
        edges d [0,i] == 2

theorem capacities :
    solutions A = [[0,1,1,0,1,1,0],[0,1,1,1,0,0,1],[1,0,0,1,1,1,0],[1,0,0,2,0,0,1]] ∧
    solutions B = [[0,1,1,1,1,0],[0,1,2,0,0,1],[1,0,0,2,1,0],[1,0,1,1,0,1]] ∧
    solutions C = [[0,2,2,0],[1,1,1,1],[2,0,0,2]] := by decide +kernel

-- Three digits denote vertices, including leading zeroes.
def digits (n : Nat) := [n/100,n/10%10,n%10]
def code (l : Block) := l.foldl (fun a b => 10*a+b) 0
def a1 := [13,24,24,35,125,134,145,235]
def a2 := [13,24,25,34,124,135,145,235]
def b1 := [14,24,25,35,125,134,135,234]
def b2 := [14,25,25,34,124,135,135,234]
def c1 := [24,24,35,35,125,125,134,134]
def c2 := [24,25,34,35,124,125,134,135]

-- Each incidence vector is packed in base 4. At most three sets are added.
def vec (x : Block) := (x.map fun i => 4^i).sum
def total (d : List Block) (ids : Block) :=
  (ids.map fun i => vec d[i]!).sum
def mates (d : List Block) (t x : Block) :=
  (choose 2 (List.range 8)).filter fun p =>
    total (t.map digits) p == total d (comp x)
def traces (d : List Block) (t : Block) :=
  ((choose 3 V).filter fun x => !(mates d t x).isEmpty).map code

theorem tracesA : traces A a1 = [] ∧ traces A a2 = [14,25,34,35,123,124,135,245] := by
  decide +kernel
theorem tracesB : traces B b2 = [] ∧
    traces B b1 = [14,15,24,25,34,35,124,125,134,135,234,235] ∧
    [14,15,24,25,134,135,234,235].map (fun n => mates B b1 (digits n)) =
      [[[4,7]],[[4,7]],[[3,7]],[[3,7]],[[0,4]],[[0,4]],[[0,3]],[[0,3]]] := by
  decide +kernel
theorem tracesC : traces C c1 = [] ∧ traces C c2 = [24,25,34,35,124,125,134,135] := by
  decide +kernel
theorem coverA : ((choose 4 V).all fun q =>
    [14,25,34,35,123,124,135,245].any fun n => sub (digits n) q) = true := by
  decide +kernel

def coords (d : List Block) (t p : Block) :=
  let u := (t.map digits).map fun x => x.map fun i => p[i]!
  (reps d).map fun x => (u.filter fun y => sub x y).length

def validCore (d : List Block) (t p : Block) :=
  p.length == 6 && (V.all fun i => p.contains i) && ((choose 2 V).all fun e => edges d e == edges d (e.map fun i => p[i]!)) &&
  (choose 2 V).all fun e => edges d e + ((t.map digits).filter fun x => sub e x).length == 2

def images (d : List Block) (t p : Block) := [coords d t V, coords d t p]
theorem orbits :
    (validCore A a1 [1,0,5,4,3,2] && validCore A a2 [0,5,4,3,2,1] &&
    validCore B b1 [0,1,2,3,5,4] && validCore B b2 [0,1,2,3,5,4] &&
    validCore C c1 [0,1,2,3,5,4] && validCore C c2 V) = true := by decide +kernel

theorem allImages :
    ((solutions A).all fun x => (images A a1 [1,0,5,4,3,2] ++ images A a2 [0,5,4,3,2,1]).contains x) = true ∧
    ((solutions B).all fun x => (images B b1 [0,1,2,3,5,4] ++ images B b2 [0,1,2,3,5,4]).contains x) = true ∧
    ((solutions C).all fun x => (images C c1 [0,1,2,3,5,4] ++ [coords C c2 V]).contains x) = true := by
  decide +kernel

-- Columns abcdefghijXYZ from bit 12 down to bit 0.
def rows := [0b1111000011000,0b0000111111000,0b1100110000100,0b1010001100100,
  0b1001101000010,0b0110010100010,0b0101011000001,0b0011100100001,
  0b1000010010011,0b0100100001011,0b0100000110101,0b0010010001101,
  0b0010100010110,0b0001000101110]
def wt (x : Nat) := ((List.range 13).filter fun i => x.testBit i).length
theorem witness :
    rows.length = 14 ∧ (rows.map wt).sum = 72 ∧
    ((choose 2 (List.range 14)).all fun p =>
      wt (rows[p[0]!]! &&& rows[p[1]!]!) ≤ 2) = true := by decide +kernel

#print axioms capacities
#print axioms orbits
#print axioms allImages
#print axioms tracesA
#print axioms tracesB
#print axioms tracesC
#print axioms coverA
#print axioms witness

def grid (i j : Nat) : Bool := i != j && (i/4 == j/4 || i%4 == j%4)
def ext (i j : Nat) := if i == 16 then j/4 == j%4 else grid i j
def supports := (List.range 17).map fun i => (List.range 16).filter (ext i)
theorem diagonal :
    (supports.map List.length).sum = 100 ∧
    ((choose 2 (List.range 17)).all fun p =>
      ((supports[p[0]!]!).filter fun j => supports[p[1]!]!.contains j).length ≤ 2) = true := by
  decide +kernel
#print axioms diagonal

def reverseCheck (d : List Block) (ys : List Block) :=
  ys.all fun y => (solutions d).contains y

theorem reverseImages :
    (reverseCheck A (images A a1 [1,0,5,4,3,2] ++ images A a2 [0,5,4,3,2,1]) &&
     reverseCheck B (images B b1 [0,1,2,3,5,4] ++ images B b2 [0,1,2,3,5,4]) &&
     reverseCheck C (images C c1 [0,1,2,3,5,4] ++ [coords C c2 V])) = true := by
  decide +kernel

def hist (l : List Nat) :=
  let w := (choose 2 (List.range l.length)).map fun p => wt (l[p[0]!]! &&& l[p[1]!]!)
  [0,1,2].map fun r => (w.filter (· == r)).length

-- Delete acghX and clear bit 6 (g). The zero column can then be removed.
def reduced := (rows.eraseIdx 3).map fun x => x &&& 8127
theorem small :
    (rows.all fun x => x < 8192) = true ∧ hist rows = [4,8,79] ∧
    hist (rows.drop 2) = [4,8,54] ∧ reduced.length = 13 ∧
    (reduced.map wt).sum = 64 ∧ (hist reduced).sum = 78 := by decide +kernel

def cut (rs cs : List Nat) :=
  (((List.range 16).filter fun i => !rs.contains i).map fun i =>
    ((List.range 16).filter fun j => !cs.contains j && grid i j).length).sum
theorem cuts :
    cut [0,1] [1,2,3] = 71 ∧ cut [0] [1,2] = 80 ∧ cut [] [0] = 90 ∧
    cut [0,1] [2,3] = 76 ∧ cut [0] [3] = 85 ∧
    [14*67/13,14*71/13,15*76/14,14*75/13,15*80/14,16*85/15] =
      [72,76,81,80,85,90] := by decide +kernel

def paley := (List.range 11).map fun i => [1,3,4,5,9].map fun x => (x+i)%11
theorem cyclic :
    ((choose 2 (List.range 11)).all fun p =>
      (paley.filter fun x => sub p x).length == 2) = true ∧
    (paley.all fun x => !(sub [0,1,3] x)) = true := by decide +kernel
#print axioms reverseImages
#print axioms small
#print axioms cuts
#print axioms cyclic
end Rect623
