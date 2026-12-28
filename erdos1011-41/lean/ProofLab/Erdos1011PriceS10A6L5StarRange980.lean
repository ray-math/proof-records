import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange980Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange980Table : List Erdos1011PriceWitness := [
  ⟨980, 4, 8, 4, 46⟩,
  ⟨980, 16, 8, 4, 46⟩,
  ⟨980, 20, 6, 6, 76⟩,
  ⟨980, 64, 8, 8, 48⟩,
  ⟨980, 68, 6, 8, 76⟩,
  ⟨980, 80, 6, 8, 76⟩,
  ⟨980, 84, 6, 8, 90⟩,
  ⟨980, 128, 8, 8, 48⟩,
  ⟨980, 132, 6, 8, 76⟩,
  ⟨980, 144, 6, 8, 76⟩,
  ⟨980, 148, 6, 8, 90⟩,
  ⟨980, 192, 6, 8, 76⟩,
  ⟨980, 196, 6, 8, 92⟩,
  ⟨980, 208, 6, 8, 92⟩,
  ⟨980, 212, 6, 10, 96⟩,
  ⟨980, 256, 8, 8, 48⟩,
  ⟨980, 260, 6, 8, 76⟩,
  ⟨980, 272, 6, 8, 76⟩,
  ⟨980, 276, 6, 8, 90⟩,
  ⟨980, 320, 6, 8, 76⟩,
  ⟨980, 324, 6, 8, 92⟩,
  ⟨980, 336, 6, 8, 92⟩,
  ⟨980, 340, 6, 10, 96⟩,
  ⟨980, 384, 6, 8, 76⟩,
  ⟨980, 388, 6, 8, 92⟩,
  ⟨980, 400, 6, 8, 92⟩,
  ⟨980, 404, 6, 10, 96⟩,
  ⟨980, 448, 4, 10, 92⟩,
  ⟨980, 452, 4, 10, 98⟩,
  ⟨980, 464, 4, 10, 98⟩,
  ⟨980, 468, 6, 10, 94⟩,
  ⟨980, 512, 8, 8, 48⟩,
  ⟨980, 516, 6, 8, 76⟩,
  ⟨980, 528, 6, 8, 76⟩,
  ⟨980, 532, 6, 8, 90⟩,
  ⟨980, 576, 6, 8, 76⟩,
  ⟨980, 580, 6, 8, 92⟩,
  ⟨980, 592, 6, 8, 92⟩,
  ⟨980, 596, 6, 10, 96⟩,
  ⟨980, 640, 6, 8, 76⟩,
  ⟨980, 644, 6, 8, 92⟩,
  ⟨980, 656, 6, 8, 92⟩,
  ⟨980, 660, 6, 10, 96⟩,
  ⟨980, 704, 4, 10, 92⟩,
  ⟨980, 708, 4, 10, 98⟩,
  ⟨980, 720, 4, 10, 98⟩,
  ⟨980, 724, 6, 10, 94⟩,
  ⟨980, 768, 6, 8, 76⟩,
  ⟨980, 772, 6, 8, 92⟩,
  ⟨980, 784, 6, 8, 92⟩,
  ⟨980, 788, 6, 10, 96⟩,
  ⟨980, 832, 4, 10, 92⟩,
  ⟨980, 836, 4, 10, 98⟩,
  ⟨980, 848, 4, 10, 98⟩,
  ⟨980, 852, 6, 10, 94⟩,
  ⟨980, 896, 4, 10, 92⟩,
  ⟨980, 900, 4, 10, 98⟩,
  ⟨980, 912, 4, 10, 98⟩,
  ⟨980, 916, 6, 10, 94⟩,
  ⟨980, 960, 2, 12, 82⟩,
  ⟨980, 964, 0, 12, 76⟩,
  ⟨980, 976, 0, 12, 76⟩,
  ⟨980, 980, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange980Keys : erdos1011PriceS10A6L5StarRange980Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange980Domain 980 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange980Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange980Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange980 {R J : Nat}
    (hR : 980 ≤ R ∧ R < 981) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange980Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange980Keys erdos1011PriceS10A6L5StarRange980Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange980
