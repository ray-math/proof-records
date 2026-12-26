import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range367Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range367Table : List Erdos1011PriceWitness := [
  ⟨367, 1, 6, 4, 52⟩,
  ⟨367, 2, 6, 6, 52⟩,
  ⟨367, 4, 6, 6, 52⟩,
  ⟨367, 5, 6, 6, 84⟩,
  ⟨367, 8, 6, 4, 52⟩,
  ⟨367, 9, 6, 6, 84⟩,
  ⟨367, 10, 6, 6, 84⟩,
  ⟨367, 32, 6, 6, 52⟩,
  ⟨367, 33, 6, 6, 84⟩,
  ⟨367, 34, 6, 8, 84⟩,
  ⟨367, 36, 6, 8, 84⟩,
  ⟨367, 37, 6, 8, 106⟩,
  ⟨367, 40, 6, 6, 84⟩,
  ⟨367, 41, 6, 8, 106⟩,
  ⟨367, 42, 6, 8, 106⟩,
  ⟨367, 64, 6, 6, 52⟩,
  ⟨367, 65, 6, 6, 84⟩,
  ⟨367, 66, 6, 8, 84⟩,
  ⟨367, 68, 6, 8, 84⟩,
  ⟨367, 69, 6, 8, 106⟩,
  ⟨367, 72, 6, 6, 84⟩,
  ⟨367, 73, 6, 8, 106⟩,
  ⟨367, 74, 6, 8, 106⟩,
  ⟨367, 96, 6, 8, 84⟩,
  ⟨367, 97, 6, 8, 106⟩,
  ⟨367, 98, 4, 10, 104⟩,
  ⟨367, 100, 4, 10, 104⟩,
  ⟨367, 101, 4, 10, 112⟩,
  ⟨367, 104, 6, 8, 106⟩,
  ⟨367, 105, 5, 10, 118⟩,
  ⟨367, 106, 4, 10, 112⟩,
  ⟨367, 256, 6, 6, 52⟩,
  ⟨367, 257, 6, 6, 84⟩,
  ⟨367, 258, 6, 8, 84⟩,
  ⟨367, 260, 6, 8, 84⟩,
  ⟨367, 261, 6, 8, 106⟩,
  ⟨367, 264, 6, 6, 84⟩,
  ⟨367, 265, 6, 8, 106⟩,
  ⟨367, 266, 6, 8, 106⟩,
  ⟨367, 288, 6, 8, 84⟩,
  ⟨367, 289, 6, 8, 106⟩,
  ⟨367, 290, 4, 10, 104⟩,
  ⟨367, 292, 4, 10, 104⟩,
  ⟨367, 293, 4, 10, 112⟩,
  ⟨367, 296, 6, 8, 106⟩,
  ⟨367, 297, 5, 10, 118⟩,
  ⟨367, 298, 4, 10, 112⟩,
  ⟨367, 320, 6, 8, 84⟩,
  ⟨367, 321, 6, 8, 106⟩,
  ⟨367, 322, 4, 10, 104⟩,
  ⟨367, 324, 4, 10, 104⟩,
  ⟨367, 325, 4, 10, 112⟩,
  ⟨367, 328, 6, 8, 106⟩,
  ⟨367, 329, 5, 10, 118⟩,
  ⟨367, 330, 4, 10, 112⟩,
  ⟨367, 352, 4, 10, 102⟩,
  ⟨367, 353, 4, 10, 110⟩,
  ⟨367, 354, 4, 10, 102⟩,
  ⟨367, 356, 4, 10, 102⟩,
  ⟨367, 357, 4, 10, 102⟩,
  ⟨367, 360, 4, 10, 110⟩,
  ⟨367, 361, 4, 10, 110⟩,
  ⟨367, 362, 4, 10, 102⟩,
  ⟨368, 16, 10, 8, 38⟩,
  ⟨368, 32, 10, 10, 40⟩,
  ⟨368, 48, 10, 10, 60⟩,
  ⟨368, 64, 10, 10, 40⟩,
  ⟨368, 80, 10, 10, 60⟩,
  ⟨368, 96, 8, 10, 58⟩,
  ⟨368, 112, 8, 10, 60⟩,
  ⟨368, 256, 10, 10, 40⟩,
  ⟨368, 272, 10, 10, 60⟩,
  ⟨368, 288, 8, 10, 58⟩,
  ⟨368, 304, 8, 10, 60⟩,
  ⟨368, 320, 8, 10, 58⟩,
  ⟨368, 336, 8, 10, 60⟩,
  ⟨368, 352, 6, 10, 52⟩,
  ⟨368, 368, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range367Keys : erdos1011PriceS10A5L5Range367Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range367Domain 367 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range367Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range367Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range367 {R J : Nat}
    (hR : 367 ≤ R ∧ R < 369) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range367Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range367Keys erdos1011PriceS10A5L5Range367Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range367
