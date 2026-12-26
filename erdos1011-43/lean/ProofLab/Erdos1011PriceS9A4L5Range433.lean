import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range433Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range433Table : List Erdos1011PriceWitness := [
  ⟨433, 1, 6, 6, 36⟩,
  ⟨433, 16, 6, 6, 36⟩,
  ⟨433, 32, 6, 6, 36⟩,
  ⟨433, 33, 6, 8, 56⟩,
  ⟨433, 48, 6, 8, 56⟩,
  ⟨433, 128, 6, 6, 36⟩,
  ⟨433, 129, 6, 8, 56⟩,
  ⟨433, 144, 6, 8, 56⟩,
  ⟨433, 160, 6, 8, 54⟩,
  ⟨433, 161, 6, 8, 62⟩,
  ⟨433, 176, 6, 8, 62⟩,
  ⟨433, 256, 6, 6, 36⟩,
  ⟨433, 257, 6, 8, 56⟩,
  ⟨433, 272, 6, 8, 56⟩,
  ⟨433, 288, 6, 8, 54⟩,
  ⟨433, 289, 6, 8, 62⟩,
  ⟨433, 304, 6, 8, 62⟩,
  ⟨433, 384, 6, 8, 54⟩,
  ⟨433, 385, 6, 8, 62⟩,
  ⟨433, 400, 6, 8, 62⟩,
  ⟨433, 416, 4, 8, 56⟩,
  ⟨433, 417, 4, 8, 52⟩,
  ⟨433, 432, 4, 8, 52⟩,
  ⟨434, 2, 8, 4, 38⟩,
  ⟨434, 16, 8, 4, 38⟩,
  ⟨434, 18, 6, 6, 60⟩,
  ⟨434, 32, 6, 8, 40⟩,
  ⟨434, 34, 6, 8, 60⟩,
  ⟨434, 48, 6, 8, 60⟩,
  ⟨434, 50, 6, 8, 68⟩,
  ⟨434, 128, 6, 8, 40⟩,
  ⟨434, 130, 6, 8, 60⟩,
  ⟨434, 144, 6, 8, 60⟩,
  ⟨434, 146, 6, 8, 68⟩,
  ⟨434, 160, 6, 8, 56⟩,
  ⟨434, 162, 6, 8, 64⟩,
  ⟨434, 176, 6, 8, 64⟩,
  ⟨434, 178, 6, 8, 60⟩,
  ⟨434, 256, 6, 8, 40⟩,
  ⟨434, 258, 6, 8, 60⟩,
  ⟨434, 272, 6, 8, 60⟩,
  ⟨434, 274, 6, 8, 68⟩,
  ⟨434, 288, 6, 8, 56⟩,
  ⟨434, 290, 6, 8, 64⟩,
  ⟨434, 304, 6, 8, 64⟩,
  ⟨434, 306, 6, 8, 60⟩,
  ⟨434, 384, 6, 8, 56⟩,
  ⟨434, 386, 6, 8, 64⟩,
  ⟨434, 400, 6, 8, 64⟩,
  ⟨434, 402, 6, 8, 60⟩,
  ⟨434, 416, 3, 8, 52⟩,
  ⟨434, 418, 0, 8, 48⟩,
  ⟨434, 432, 0, 8, 48⟩]

theorem erdos1011PriceS9A4L5Range433Keys : erdos1011PriceS9A4L5Range433Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range433Domain 433 2 := by decide +kernel

theorem erdos1011PriceS9A4L5Range433Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range433Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range433 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 435) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range433Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range433Keys erdos1011PriceS9A4L5Range433Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range433
