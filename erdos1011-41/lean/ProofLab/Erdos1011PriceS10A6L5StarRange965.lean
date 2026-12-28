import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange965Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange965Table : List Erdos1011PriceWitness := [
  ⟨965, 1, 8, 4, 46⟩,
  ⟨965, 4, 8, 4, 46⟩,
  ⟨965, 5, 6, 6, 76⟩,
  ⟨965, 64, 8, 8, 48⟩,
  ⟨965, 65, 6, 8, 76⟩,
  ⟨965, 68, 6, 8, 76⟩,
  ⟨965, 69, 6, 8, 90⟩,
  ⟨965, 128, 8, 8, 48⟩,
  ⟨965, 129, 6, 8, 76⟩,
  ⟨965, 132, 6, 8, 76⟩,
  ⟨965, 133, 6, 8, 90⟩,
  ⟨965, 192, 6, 8, 76⟩,
  ⟨965, 193, 6, 8, 92⟩,
  ⟨965, 196, 6, 8, 92⟩,
  ⟨965, 197, 6, 10, 96⟩,
  ⟨965, 256, 8, 8, 48⟩,
  ⟨965, 257, 6, 8, 76⟩,
  ⟨965, 260, 6, 8, 76⟩,
  ⟨965, 261, 6, 8, 90⟩,
  ⟨965, 320, 6, 8, 76⟩,
  ⟨965, 321, 6, 8, 92⟩,
  ⟨965, 324, 6, 8, 92⟩,
  ⟨965, 325, 6, 10, 96⟩,
  ⟨965, 384, 6, 8, 76⟩,
  ⟨965, 385, 6, 8, 92⟩,
  ⟨965, 388, 6, 8, 92⟩,
  ⟨965, 389, 6, 10, 96⟩,
  ⟨965, 448, 4, 10, 92⟩,
  ⟨965, 449, 4, 10, 98⟩,
  ⟨965, 452, 4, 10, 98⟩,
  ⟨965, 453, 6, 10, 94⟩,
  ⟨965, 512, 8, 8, 48⟩,
  ⟨965, 513, 6, 8, 76⟩,
  ⟨965, 516, 6, 8, 76⟩,
  ⟨965, 517, 6, 8, 90⟩,
  ⟨965, 576, 6, 8, 76⟩,
  ⟨965, 577, 6, 8, 92⟩,
  ⟨965, 580, 6, 8, 92⟩,
  ⟨965, 581, 6, 10, 96⟩,
  ⟨965, 640, 6, 8, 76⟩,
  ⟨965, 641, 6, 8, 92⟩,
  ⟨965, 644, 6, 8, 92⟩,
  ⟨965, 645, 6, 10, 96⟩,
  ⟨965, 704, 4, 10, 92⟩,
  ⟨965, 705, 4, 10, 98⟩,
  ⟨965, 708, 4, 10, 98⟩,
  ⟨965, 709, 6, 10, 94⟩,
  ⟨965, 768, 6, 8, 76⟩,
  ⟨965, 769, 6, 8, 92⟩,
  ⟨965, 772, 6, 8, 92⟩,
  ⟨965, 773, 6, 10, 96⟩,
  ⟨965, 832, 4, 10, 92⟩,
  ⟨965, 833, 4, 10, 98⟩,
  ⟨965, 836, 4, 10, 98⟩,
  ⟨965, 837, 6, 10, 94⟩,
  ⟨965, 896, 4, 10, 92⟩,
  ⟨965, 897, 4, 10, 98⟩,
  ⟨965, 900, 4, 10, 98⟩,
  ⟨965, 901, 6, 10, 94⟩,
  ⟨965, 960, 2, 12, 82⟩,
  ⟨965, 961, 0, 12, 76⟩,
  ⟨965, 964, 0, 12, 76⟩,
  ⟨965, 965, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange965Keys : erdos1011PriceS10A6L5StarRange965Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange965Domain 965 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange965Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange965Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange965 {R J : Nat}
    (hR : 965 ≤ R ∧ R < 966) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange965Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange965Keys erdos1011PriceS10A6L5StarRange965Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange965
