import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange383J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 357))
def erdos1011PriceS10A6L5StarRange383J0Table : List Erdos1011PriceWitness := [
  ⟨383, 1, 4, 4, 48⟩,
  ⟨383, 2, 4, 4, 48⟩,
  ⟨383, 4, 4, 4, 48⟩,
  ⟨383, 5, 4, 6, 74⟩,
  ⟨383, 8, 4, 4, 48⟩,
  ⟨383, 9, 4, 6, 74⟩,
  ⟨383, 10, 4, 6, 74⟩,
  ⟨383, 16, 4, 4, 48⟩,
  ⟨383, 18, 4, 6, 74⟩,
  ⟨383, 20, 4, 6, 74⟩,
  ⟨383, 32, 4, 4, 48⟩,
  ⟨383, 33, 4, 6, 74⟩,
  ⟨383, 34, 4, 6, 74⟩,
  ⟨383, 36, 4, 6, 74⟩,
  ⟨383, 37, 4, 8, 96⟩,
  ⟨383, 40, 4, 6, 74⟩,
  ⟨383, 41, 4, 8, 96⟩,
  ⟨383, 42, 4, 8, 96⟩,
  ⟨383, 48, 4, 6, 74⟩,
  ⟨383, 50, 4, 8, 96⟩,
  ⟨383, 52, 4, 8, 96⟩,
  ⟨383, 64, 4, 4, 48⟩,
  ⟨383, 65, 4, 6, 74⟩,
  ⟨383, 66, 4, 6, 74⟩,
  ⟨383, 68, 4, 6, 74⟩,
  ⟨383, 69, 4, 8, 96⟩,
  ⟨383, 72, 4, 6, 74⟩,
  ⟨383, 73, 4, 8, 96⟩,
  ⟨383, 74, 4, 8, 96⟩,
  ⟨383, 80, 4, 6, 74⟩,
  ⟨383, 82, 4, 8, 96⟩,
  ⟨383, 84, 4, 8, 96⟩,
  ⟨383, 96, 4, 6, 74⟩,
  ⟨383, 97, 4, 8, 96⟩,
  ⟨383, 98, 4, 8, 96⟩,
  ⟨383, 100, 4, 8, 96⟩,
  ⟨383, 101, 4, 10, 114⟩,
  ⟨383, 104, 4, 8, 96⟩,
  ⟨383, 105, 4, 10, 114⟩,
  ⟨383, 106, 4, 10, 114⟩,
  ⟨383, 112, 4, 8, 96⟩,
  ⟨383, 114, 4, 10, 114⟩,
  ⟨383, 116, 4, 10, 114⟩,
  ⟨383, 256, 4, 4, 48⟩,
  ⟨383, 257, 4, 6, 74⟩,
  ⟨383, 258, 4, 6, 74⟩,
  ⟨383, 260, 4, 6, 74⟩,
  ⟨383, 261, 4, 8, 96⟩,
  ⟨383, 264, 4, 6, 74⟩,
  ⟨383, 265, 4, 8, 96⟩,
  ⟨383, 266, 4, 8, 96⟩,
  ⟨383, 272, 4, 6, 74⟩,
  ⟨383, 274, 4, 8, 96⟩,
  ⟨383, 276, 4, 8, 96⟩,
  ⟨383, 288, 4, 6, 74⟩,
  ⟨383, 289, 4, 8, 96⟩,
  ⟨383, 290, 4, 8, 96⟩,
  ⟨383, 292, 4, 8, 96⟩,
  ⟨383, 293, 4, 10, 114⟩,
  ⟨383, 296, 4, 8, 96⟩,
  ⟨383, 297, 4, 10, 114⟩,
  ⟨383, 298, 4, 10, 114⟩,
  ⟨383, 304, 4, 8, 96⟩,
  ⟨383, 306, 4, 10, 114⟩,
  ⟨383, 308, 4, 10, 114⟩,
  ⟨383, 320, 4, 6, 74⟩,
  ⟨383, 321, 4, 8, 96⟩,
  ⟨383, 322, 4, 8, 96⟩,
  ⟨383, 324, 4, 8, 96⟩,
  ⟨383, 325, 4, 10, 114⟩,
  ⟨383, 328, 4, 8, 96⟩,
  ⟨383, 329, 4, 10, 114⟩,
  ⟨383, 330, 4, 10, 114⟩,
  ⟨383, 336, 4, 8, 96⟩,
  ⟨383, 338, 4, 10, 114⟩,
  ⟨383, 340, 4, 10, 114⟩,
  ⟨383, 352, 4, 8, 96⟩,
  ⟨383, 353, 4, 10, 114⟩,
  ⟨383, 354, 4, 10, 114⟩,
  ⟨383, 356, 4, 10, 114⟩]

theorem erdos1011PriceS10A6L5StarRange383J0Keys : erdos1011PriceS10A6L5StarRange383J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange383J0Domain 383 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange383J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange383J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange383J0 {R J : Nat}
    (hR : 383 ≤ R ∧ R < 384) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 357)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange383J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange383J0Keys erdos1011PriceS10A6L5StarRange383J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange383J0
