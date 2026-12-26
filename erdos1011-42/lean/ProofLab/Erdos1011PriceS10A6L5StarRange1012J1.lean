import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1012J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (644 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange1012J1Table : List Erdos1011PriceWitness := [
  ⟨1012, 644, 4, 6, 84⟩,
  ⟨1012, 656, 4, 6, 84⟩,
  ⟨1012, 660, 4, 8, 92⟩,
  ⟨1012, 672, 4, 8, 84⟩,
  ⟨1012, 676, 4, 8, 94⟩,
  ⟨1012, 688, 4, 8, 94⟩,
  ⟨1012, 692, 4, 8, 98⟩,
  ⟨1012, 704, 4, 8, 84⟩,
  ⟨1012, 708, 4, 8, 94⟩,
  ⟨1012, 720, 4, 8, 94⟩,
  ⟨1012, 724, 4, 8, 98⟩,
  ⟨1012, 736, 2, 10, 90⟩,
  ⟨1012, 740, 2, 10, 94⟩,
  ⟨1012, 752, 2, 10, 94⟩,
  ⟨1012, 756, 2, 10, 96⟩,
  ⟨1012, 768, 4, 6, 68⟩,
  ⟨1012, 772, 4, 6, 84⟩,
  ⟨1012, 784, 4, 6, 84⟩,
  ⟨1012, 788, 4, 8, 92⟩,
  ⟨1012, 800, 4, 8, 84⟩,
  ⟨1012, 804, 4, 8, 94⟩,
  ⟨1012, 816, 4, 8, 94⟩,
  ⟨1012, 820, 4, 8, 98⟩,
  ⟨1012, 832, 4, 8, 84⟩,
  ⟨1012, 836, 4, 8, 94⟩,
  ⟨1012, 848, 4, 8, 94⟩,
  ⟨1012, 852, 4, 8, 98⟩,
  ⟨1012, 864, 2, 10, 90⟩,
  ⟨1012, 868, 2, 10, 94⟩,
  ⟨1012, 880, 2, 10, 94⟩,
  ⟨1012, 884, 2, 10, 96⟩,
  ⟨1012, 896, 4, 8, 84⟩,
  ⟨1012, 900, 4, 8, 94⟩,
  ⟨1012, 912, 4, 8, 94⟩,
  ⟨1012, 916, 4, 8, 98⟩,
  ⟨1012, 928, 2, 10, 90⟩,
  ⟨1012, 932, 2, 10, 94⟩,
  ⟨1012, 944, 2, 10, 94⟩,
  ⟨1012, 948, 2, 10, 96⟩,
  ⟨1012, 960, 2, 10, 90⟩,
  ⟨1012, 964, 2, 10, 94⟩,
  ⟨1012, 976, 2, 10, 94⟩,
  ⟨1012, 980, 2, 10, 96⟩,
  ⟨1012, 992, 0, 12, 76⟩,
  ⟨1012, 996, 0, 12, 78⟩,
  ⟨1012, 1008, 0, 12, 78⟩]

theorem erdos1011PriceS10A6L5StarRange1012J1Keys : erdos1011PriceS10A6L5StarRange1012J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1012J1Domain 1012 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1012J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1012J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1012J1 {R J : Nat}
    (hR : 1012 ≤ R ∧ R < 1013) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 644 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1012J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1012J1Keys erdos1011PriceS10A6L5StarRange1012J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1012J1
