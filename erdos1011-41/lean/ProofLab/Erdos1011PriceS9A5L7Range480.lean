import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range480Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range480Table : List Erdos1011PriceWitness := [
  ⟨480, 32, 6, 6, 28⟩,
  ⟨480, 64, 6, 6, 28⟩,
  ⟨480, 128, 6, 6, 28⟩,
  ⟨480, 160, 6, 8, 42⟩,
  ⟨480, 192, 6, 8, 42⟩,
  ⟨480, 256, 6, 6, 28⟩,
  ⟨480, 288, 6, 8, 42⟩,
  ⟨480, 320, 6, 8, 42⟩,
  ⟨480, 384, 6, 8, 42⟩,
  ⟨480, 416, 4, 10, 48⟩,
  ⟨480, 448, 4, 10, 48⟩,
  ⟨481, 1, 6, 4, 30⟩,
  ⟨481, 32, 6, 4, 30⟩,
  ⟨481, 33, 6, 6, 48⟩,
  ⟨481, 64, 6, 6, 30⟩,
  ⟨481, 128, 6, 6, 30⟩,
  ⟨481, 129, 6, 6, 50⟩,
  ⟨481, 160, 6, 6, 50⟩,
  ⟨481, 161, 4, 8, 60⟩,
  ⟨481, 192, 4, 8, 50⟩,
  ⟨481, 256, 6, 6, 30⟩,
  ⟨481, 257, 6, 6, 50⟩,
  ⟨481, 288, 6, 6, 50⟩,
  ⟨481, 289, 4, 8, 60⟩,
  ⟨481, 320, 4, 8, 50⟩,
  ⟨481, 384, 4, 8, 50⟩,
  ⟨481, 385, 4, 8, 58⟩,
  ⟨481, 416, 4, 8, 58⟩,
  ⟨481, 417, 4, 8, 62⟩,
  ⟨481, 448, 4, 8, 58⟩,
  ⟨482, 2, 6, 4, 32⟩,
  ⟨482, 32, 6, 6, 34⟩,
  ⟨482, 34, 6, 6, 52⟩,
  ⟨482, 64, 6, 4, 34⟩,
  ⟨482, 66, 6, 6, 52⟩,
  ⟨482, 128, 6, 6, 34⟩,
  ⟨482, 130, 6, 6, 52⟩,
  ⟨482, 160, 4, 8, 54⟩,
  ⟨482, 162, 4, 8, 62⟩,
  ⟨482, 192, 6, 6, 54⟩,
  ⟨482, 194, 6, 8, 62⟩,
  ⟨482, 256, 6, 6, 34⟩,
  ⟨482, 258, 6, 6, 52⟩,
  ⟨482, 288, 4, 8, 54⟩,
  ⟨482, 290, 4, 8, 62⟩,
  ⟨482, 320, 6, 6, 54⟩,
  ⟨482, 322, 6, 8, 62⟩,
  ⟨482, 384, 4, 8, 48⟩,
  ⟨482, 386, 4, 8, 56⟩,
  ⟨482, 416, 3, 8, 56⟩,
  ⟨482, 418, 2, 8, 58⟩,
  ⟨482, 448, 4, 8, 56⟩,
  ⟨482, 450, 4, 8, 60⟩]

theorem erdos1011PriceS9A5L7Range480Keys : erdos1011PriceS9A5L7Range480Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range480Domain 480 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range480Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range480Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range480 {R J : Nat}
    (hR : 480 ≤ R ∧ R < 483) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range480Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range480Keys erdos1011PriceS9A5L7Range480Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range480
