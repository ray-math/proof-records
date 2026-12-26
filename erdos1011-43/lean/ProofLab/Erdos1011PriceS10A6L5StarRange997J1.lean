import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange997J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange997J1Table : List Erdos1011PriceWitness := [
  ⟨997, 641, 4, 6, 84⟩,
  ⟨997, 644, 4, 6, 84⟩,
  ⟨997, 645, 4, 8, 92⟩,
  ⟨997, 672, 4, 8, 84⟩,
  ⟨997, 673, 4, 8, 94⟩,
  ⟨997, 676, 4, 8, 94⟩,
  ⟨997, 677, 4, 8, 98⟩,
  ⟨997, 704, 4, 8, 84⟩,
  ⟨997, 705, 4, 8, 94⟩,
  ⟨997, 708, 4, 8, 94⟩,
  ⟨997, 709, 4, 8, 98⟩,
  ⟨997, 736, 2, 10, 90⟩,
  ⟨997, 737, 2, 10, 94⟩,
  ⟨997, 740, 2, 10, 94⟩,
  ⟨997, 741, 2, 10, 96⟩,
  ⟨997, 768, 4, 6, 68⟩,
  ⟨997, 769, 4, 6, 84⟩,
  ⟨997, 772, 4, 6, 84⟩,
  ⟨997, 773, 4, 8, 92⟩,
  ⟨997, 800, 4, 8, 84⟩,
  ⟨997, 801, 4, 8, 94⟩,
  ⟨997, 804, 4, 8, 94⟩,
  ⟨997, 805, 4, 8, 98⟩,
  ⟨997, 832, 4, 8, 84⟩,
  ⟨997, 833, 4, 8, 94⟩,
  ⟨997, 836, 4, 8, 94⟩,
  ⟨997, 837, 4, 8, 98⟩,
  ⟨997, 864, 2, 10, 90⟩,
  ⟨997, 865, 2, 10, 94⟩,
  ⟨997, 868, 2, 10, 94⟩,
  ⟨997, 869, 2, 10, 96⟩,
  ⟨997, 896, 4, 8, 84⟩,
  ⟨997, 897, 4, 8, 94⟩,
  ⟨997, 900, 4, 8, 94⟩,
  ⟨997, 901, 4, 8, 98⟩,
  ⟨997, 928, 2, 10, 90⟩,
  ⟨997, 929, 2, 10, 94⟩,
  ⟨997, 932, 2, 10, 94⟩,
  ⟨997, 933, 2, 10, 96⟩,
  ⟨997, 960, 2, 10, 90⟩,
  ⟨997, 961, 2, 10, 94⟩,
  ⟨997, 964, 2, 10, 94⟩,
  ⟨997, 965, 2, 10, 96⟩,
  ⟨997, 992, 0, 12, 76⟩,
  ⟨997, 993, 0, 12, 78⟩,
  ⟨997, 996, 0, 12, 78⟩]

theorem erdos1011PriceS10A6L5StarRange997J1Keys : erdos1011PriceS10A6L5StarRange997J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange997J1Domain 997 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange997J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange997J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange997J1 {R J : Nat}
    (hR : 997 ≤ R ∧ R < 998) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange997J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange997J1Keys erdos1011PriceS10A6L5StarRange997J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange997J1
