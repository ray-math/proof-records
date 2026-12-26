import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range504Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range504Table : List Erdos1011PriceWitness := [
  ⟨504, 8, 4, 4, 32⟩,
  ⟨504, 16, 4, 4, 32⟩,
  ⟨504, 32, 4, 4, 32⟩,
  ⟨504, 40, 4, 6, 50⟩,
  ⟨504, 48, 4, 6, 50⟩,
  ⟨504, 64, 4, 4, 32⟩,
  ⟨504, 72, 4, 6, 50⟩,
  ⟨504, 80, 4, 6, 50⟩,
  ⟨504, 96, 4, 6, 50⟩,
  ⟨504, 104, 4, 6, 64⟩,
  ⟨504, 112, 4, 6, 64⟩,
  ⟨504, 128, 4, 4, 32⟩,
  ⟨504, 136, 4, 6, 50⟩,
  ⟨504, 144, 4, 6, 50⟩,
  ⟨504, 160, 4, 6, 50⟩,
  ⟨504, 168, 4, 6, 64⟩,
  ⟨504, 176, 4, 6, 64⟩,
  ⟨504, 192, 4, 6, 50⟩,
  ⟨504, 200, 4, 6, 64⟩,
  ⟨504, 208, 4, 6, 64⟩,
  ⟨504, 224, 3, 8, 63⟩,
  ⟨504, 232, 3, 8, 70⟩,
  ⟨504, 240, 3, 8, 70⟩,
  ⟨504, 256, 4, 4, 32⟩,
  ⟨504, 264, 4, 6, 50⟩,
  ⟨504, 272, 4, 6, 50⟩,
  ⟨504, 288, 4, 6, 50⟩,
  ⟨504, 296, 4, 6, 64⟩,
  ⟨504, 304, 4, 6, 64⟩,
  ⟨504, 320, 4, 6, 50⟩,
  ⟨504, 328, 4, 6, 64⟩,
  ⟨504, 336, 4, 6, 64⟩,
  ⟨504, 352, 3, 8, 63⟩,
  ⟨504, 360, 3, 8, 70⟩,
  ⟨504, 368, 3, 8, 70⟩,
  ⟨504, 384, 4, 6, 50⟩,
  ⟨504, 392, 4, 6, 64⟩,
  ⟨504, 400, 4, 6, 64⟩,
  ⟨504, 416, 3, 8, 63⟩,
  ⟨504, 424, 3, 8, 70⟩,
  ⟨504, 432, 3, 8, 70⟩,
  ⟨504, 448, 3, 8, 63⟩,
  ⟨504, 456, 3, 8, 70⟩,
  ⟨504, 464, 3, 8, 70⟩,
  ⟨504, 480, 0, 10, 60⟩,
  ⟨504, 488, 0, 10, 60⟩,
  ⟨504, 496, 0, 10, 60⟩]

theorem erdos1011PriceS9A5L5Range504Keys : erdos1011PriceS9A5L5Range504Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range504Domain 504 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range504Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range504Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range504 {R J : Nat}
    (hR : 504 ≤ R ∧ R < 505) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range504Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range504Keys erdos1011PriceS9A5L5Range504Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range504
