import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange995J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (864 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange995J1Table : List Erdos1011PriceWitness := [
  ⟨995, 864, 3, 10, 88⟩,
  ⟨995, 865, 2, 10, 94⟩,
  ⟨995, 866, 2, 10, 94⟩,
  ⟨995, 896, 4, 8, 78⟩,
  ⟨995, 897, 4, 8, 90⟩,
  ⟨995, 898, 4, 8, 90⟩,
  ⟨995, 928, 3, 10, 88⟩,
  ⟨995, 929, 2, 10, 94⟩,
  ⟨995, 930, 2, 10, 94⟩,
  ⟨995, 960, 3, 10, 88⟩,
  ⟨995, 961, 2, 10, 94⟩,
  ⟨995, 962, 2, 10, 94⟩,
  ⟨995, 992, 0, 12, 80⟩,
  ⟨995, 993, 0, 12, 82⟩,
  ⟨995, 994, 0, 12, 82⟩]

theorem erdos1011PriceS10A6L5StarRange995J1Keys : erdos1011PriceS10A6L5StarRange995J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange995J1Domain 995 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange995J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange995J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange995J1 {R J : Nat}
    (hR : 995 ≤ R ∧ R < 996) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 864 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange995J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange995J1Keys erdos1011PriceS10A6L5StarRange995J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange995J1
