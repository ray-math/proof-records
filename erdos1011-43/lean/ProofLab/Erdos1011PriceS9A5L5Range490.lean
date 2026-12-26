import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range490Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range490Table : List Erdos1011PriceWitness := [
  ⟨490, 2, 6, 2, 34⟩,
  ⟨490, 8, 6, 2, 34⟩,
  ⟨490, 10, 4, 4, 56⟩,
  ⟨490, 32, 6, 6, 36⟩,
  ⟨490, 34, 4, 6, 56⟩,
  ⟨490, 40, 4, 6, 56⟩,
  ⟨490, 42, 4, 6, 66⟩,
  ⟨490, 64, 6, 6, 36⟩,
  ⟨490, 66, 4, 6, 56⟩,
  ⟨490, 72, 4, 6, 56⟩,
  ⟨490, 74, 4, 6, 66⟩,
  ⟨490, 96, 4, 6, 56⟩,
  ⟨490, 98, 4, 6, 68⟩,
  ⟨490, 104, 4, 6, 68⟩,
  ⟨490, 106, 4, 8, 72⟩,
  ⟨490, 128, 6, 6, 36⟩,
  ⟨490, 130, 4, 6, 56⟩,
  ⟨490, 136, 4, 6, 56⟩,
  ⟨490, 138, 4, 6, 66⟩,
  ⟨490, 160, 4, 6, 56⟩,
  ⟨490, 162, 4, 6, 68⟩,
  ⟨490, 168, 4, 6, 68⟩,
  ⟨490, 170, 4, 8, 72⟩,
  ⟨490, 192, 4, 6, 56⟩,
  ⟨490, 194, 4, 6, 68⟩,
  ⟨490, 200, 4, 6, 68⟩,
  ⟨490, 202, 4, 8, 72⟩,
  ⟨490, 224, 3, 8, 66⟩,
  ⟨490, 226, 2, 8, 72⟩,
  ⟨490, 232, 2, 8, 72⟩,
  ⟨490, 234, 2, 8, 74⟩,
  ⟨490, 256, 6, 6, 36⟩,
  ⟨490, 258, 4, 6, 56⟩,
  ⟨490, 264, 4, 6, 56⟩,
  ⟨490, 266, 4, 6, 66⟩,
  ⟨490, 288, 4, 6, 56⟩,
  ⟨490, 290, 4, 6, 68⟩,
  ⟨490, 296, 4, 6, 68⟩,
  ⟨490, 298, 4, 8, 72⟩,
  ⟨490, 320, 4, 6, 56⟩,
  ⟨490, 322, 4, 6, 68⟩,
  ⟨490, 328, 4, 6, 68⟩,
  ⟨490, 330, 4, 8, 72⟩,
  ⟨490, 352, 3, 8, 66⟩,
  ⟨490, 354, 2, 8, 72⟩,
  ⟨490, 360, 2, 8, 72⟩,
  ⟨490, 362, 2, 8, 74⟩,
  ⟨490, 384, 4, 6, 56⟩,
  ⟨490, 386, 4, 6, 68⟩,
  ⟨490, 392, 4, 6, 68⟩,
  ⟨490, 394, 4, 8, 72⟩,
  ⟨490, 416, 3, 8, 66⟩,
  ⟨490, 418, 2, 8, 72⟩,
  ⟨490, 424, 2, 8, 72⟩,
  ⟨490, 426, 2, 8, 74⟩,
  ⟨490, 448, 3, 8, 66⟩,
  ⟨490, 450, 2, 8, 72⟩,
  ⟨490, 456, 2, 8, 72⟩,
  ⟨490, 458, 2, 8, 74⟩,
  ⟨490, 480, 0, 10, 56⟩,
  ⟨490, 482, 0, 10, 56⟩,
  ⟨490, 488, 0, 10, 56⟩]

theorem erdos1011PriceS9A5L5Range490Keys : erdos1011PriceS9A5L5Range490Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range490Domain 490 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range490Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range490Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range490 {R J : Nat}
    (hR : 490 ≤ R ∧ R < 491) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range490Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range490Keys erdos1011PriceS9A5L5Range490Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range490
