import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range433Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range433Table : List Erdos1011PriceWitness := [
  ⟨433, 1, 6, 6, 32⟩,
  ⟨433, 16, 6, 6, 32⟩,
  ⟨433, 17, 6, 6, 52⟩,
  ⟨433, 32, 6, 4, 32⟩,
  ⟨433, 33, 6, 6, 50⟩,
  ⟨433, 128, 6, 4, 32⟩,
  ⟨433, 129, 6, 6, 50⟩,
  ⟨433, 144, 6, 6, 50⟩,
  ⟨433, 145, 4, 6, 60⟩,
  ⟨433, 160, 6, 6, 52⟩,
  ⟨433, 161, 6, 6, 62⟩,
  ⟨433, 256, 6, 6, 32⟩,
  ⟨433, 272, 4, 8, 48⟩,
  ⟨433, 288, 4, 6, 50⟩,
  ⟨434, 2, 6, 4, 32⟩,
  ⟨434, 16, 6, 6, 32⟩,
  ⟨434, 18, 4, 6, 50⟩,
  ⟨434, 32, 6, 6, 32⟩,
  ⟨434, 34, 6, 6, 50⟩,
  ⟨434, 128, 6, 6, 32⟩,
  ⟨434, 130, 6, 6, 50⟩,
  ⟨434, 144, 4, 6, 50⟩,
  ⟨434, 146, 4, 6, 54⟩,
  ⟨434, 160, 6, 6, 54⟩,
  ⟨434, 162, 4, 6, 62⟩,
  ⟨434, 256, 6, 6, 32⟩,
  ⟨434, 258, 6, 6, 52⟩,
  ⟨434, 272, 4, 6, 50⟩,
  ⟨434, 274, 4, 8, 56⟩,
  ⟨434, 288, 6, 6, 50⟩,
  ⟨434, 290, 4, 6, 60⟩,
  ⟨435, 1, 4, 6, 34⟩,
  ⟨435, 2, 4, 4, 36⟩,
  ⟨435, 16, 4, 4, 36⟩,
  ⟨435, 17, 4, 6, 52⟩,
  ⟨435, 18, 4, 6, 52⟩,
  ⟨435, 32, 6, 4, 34⟩,
  ⟨435, 33, 4, 6, 52⟩,
  ⟨435, 34, 4, 4, 54⟩,
  ⟨435, 128, 6, 4, 34⟩,
  ⟨435, 129, 4, 6, 52⟩,
  ⟨435, 130, 4, 4, 54⟩,
  ⟨435, 144, 4, 4, 54⟩,
  ⟨435, 145, 4, 6, 64⟩,
  ⟨435, 146, 4, 6, 62⟩,
  ⟨435, 160, 4, 4, 56⟩,
  ⟨435, 161, 4, 6, 66⟩,
  ⟨435, 162, 4, 6, 66⟩,
  ⟨435, 256, 4, 6, 34⟩,
  ⟨435, 258, 4, 6, 52⟩,
  ⟨435, 272, 4, 6, 52⟩,
  ⟨435, 274, 3, 6, 64⟩,
  ⟨435, 288, 4, 6, 52⟩,
  ⟨435, 290, 4, 6, 64⟩,
  ⟨436, 4, 6, 4, 32⟩,
  ⟨436, 16, 6, 6, 32⟩,
  ⟨436, 20, 6, 6, 52⟩,
  ⟨436, 32, 6, 6, 32⟩,
  ⟨436, 36, 6, 6, 50⟩,
  ⟨436, 128, 6, 6, 32⟩,
  ⟨436, 132, 6, 6, 50⟩,
  ⟨436, 144, 6, 6, 50⟩,
  ⟨436, 148, 4, 6, 60⟩,
  ⟨436, 160, 6, 6, 54⟩,
  ⟨436, 164, 4, 6, 62⟩,
  ⟨436, 256, 6, 6, 32⟩,
  ⟨436, 260, 4, 6, 50⟩,
  ⟨436, 272, 4, 6, 50⟩,
  ⟨436, 276, 4, 8, 56⟩,
  ⟨436, 288, 4, 6, 50⟩,
  ⟨436, 292, 4, 6, 54⟩]

theorem erdos1011PriceS9A4L9Range433Keys : erdos1011PriceS9A4L9Range433Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range433Domain 433 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range433Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range433Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range433 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 437) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range433Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range433Keys erdos1011PriceS9A4L9Range433Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range433
