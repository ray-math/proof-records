import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange969Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange969Table : List Erdos1011PriceWitness := [
  ⟨969, 1, 8, 4, 46⟩,
  ⟨969, 8, 8, 4, 46⟩,
  ⟨969, 9, 6, 6, 76⟩,
  ⟨969, 64, 8, 8, 48⟩,
  ⟨969, 65, 6, 8, 76⟩,
  ⟨969, 72, 6, 8, 76⟩,
  ⟨969, 73, 6, 8, 90⟩,
  ⟨969, 128, 8, 8, 48⟩,
  ⟨969, 129, 6, 8, 76⟩,
  ⟨969, 136, 6, 8, 76⟩,
  ⟨969, 137, 6, 8, 90⟩,
  ⟨969, 192, 6, 8, 76⟩,
  ⟨969, 193, 6, 8, 92⟩,
  ⟨969, 200, 6, 8, 92⟩,
  ⟨969, 201, 6, 10, 96⟩,
  ⟨969, 256, 8, 8, 48⟩,
  ⟨969, 257, 6, 8, 76⟩,
  ⟨969, 264, 6, 8, 76⟩,
  ⟨969, 265, 6, 8, 90⟩,
  ⟨969, 320, 6, 8, 76⟩,
  ⟨969, 321, 6, 8, 92⟩,
  ⟨969, 328, 6, 8, 92⟩,
  ⟨969, 329, 6, 10, 96⟩,
  ⟨969, 384, 6, 8, 76⟩,
  ⟨969, 385, 6, 8, 92⟩,
  ⟨969, 392, 6, 8, 92⟩,
  ⟨969, 393, 6, 10, 96⟩,
  ⟨969, 448, 4, 10, 92⟩,
  ⟨969, 449, 4, 10, 98⟩,
  ⟨969, 456, 4, 10, 98⟩,
  ⟨969, 457, 6, 10, 94⟩,
  ⟨969, 512, 8, 8, 48⟩,
  ⟨969, 513, 6, 8, 76⟩,
  ⟨969, 520, 6, 8, 76⟩,
  ⟨969, 521, 6, 8, 90⟩,
  ⟨969, 576, 6, 8, 76⟩,
  ⟨969, 577, 6, 8, 92⟩,
  ⟨969, 584, 6, 8, 92⟩,
  ⟨969, 585, 6, 10, 96⟩,
  ⟨969, 640, 6, 8, 76⟩,
  ⟨969, 641, 6, 8, 92⟩,
  ⟨969, 648, 6, 8, 92⟩,
  ⟨969, 649, 6, 10, 96⟩,
  ⟨969, 704, 4, 10, 92⟩,
  ⟨969, 705, 4, 10, 98⟩,
  ⟨969, 712, 4, 10, 98⟩,
  ⟨969, 713, 6, 10, 94⟩,
  ⟨969, 768, 6, 8, 76⟩,
  ⟨969, 769, 6, 8, 92⟩,
  ⟨969, 776, 6, 8, 92⟩,
  ⟨969, 777, 6, 10, 96⟩,
  ⟨969, 832, 4, 10, 92⟩,
  ⟨969, 833, 4, 10, 98⟩,
  ⟨969, 840, 4, 10, 98⟩,
  ⟨969, 841, 6, 10, 94⟩,
  ⟨969, 896, 4, 10, 92⟩,
  ⟨969, 897, 4, 10, 98⟩,
  ⟨969, 904, 4, 10, 98⟩,
  ⟨969, 905, 6, 10, 94⟩,
  ⟨969, 960, 2, 12, 86⟩,
  ⟨969, 961, 2, 12, 84⟩,
  ⟨969, 968, 2, 12, 84⟩,
  ⟨969, 969, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange969Keys : erdos1011PriceS10A7L5EdgeRange969Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange969Domain 969 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange969Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange969Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange969 {R J : Nat}
    (hR : 969 ≤ R ∧ R < 970) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange969Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange969Keys erdos1011PriceS10A7L5EdgeRange969Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange969
