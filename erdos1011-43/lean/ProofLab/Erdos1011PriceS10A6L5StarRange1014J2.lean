import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1014J2Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (852 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange1014J2Table : List Erdos1011PriceWitness := [
  ⟨1014, 852, 3, 9, 106⟩,
  ⟨1014, 864, 2, 10, 90⟩,
  ⟨1014, 866, 2, 10, 96⟩,
  ⟨1014, 868, 2, 10, 96⟩,
  ⟨1014, 880, 2, 10, 98⟩,
  ⟨1014, 882, 2, 10, 102⟩,
  ⟨1014, 884, 2, 10, 102⟩,
  ⟨1014, 896, 3, 8, 87⟩,
  ⟨1014, 898, 3, 9, 99⟩,
  ⟨1014, 900, 3, 9, 99⟩,
  ⟨1014, 912, 3, 8, 98⟩,
  ⟨1014, 914, 3, 9, 106⟩,
  ⟨1014, 916, 3, 9, 106⟩,
  ⟨1014, 928, 2, 10, 90⟩,
  ⟨1014, 930, 2, 10, 96⟩,
  ⟨1014, 932, 2, 10, 96⟩,
  ⟨1014, 944, 2, 10, 98⟩,
  ⟨1014, 946, 2, 10, 102⟩,
  ⟨1014, 948, 2, 10, 102⟩,
  ⟨1014, 960, 2, 10, 90⟩,
  ⟨1014, 962, 2, 10, 96⟩,
  ⟨1014, 964, 2, 10, 96⟩,
  ⟨1014, 976, 2, 10, 98⟩,
  ⟨1014, 978, 2, 10, 102⟩,
  ⟨1014, 980, 2, 10, 102⟩,
  ⟨1014, 992, 0, 12, 82⟩,
  ⟨1014, 994, 0, 12, 84⟩,
  ⟨1014, 996, 0, 12, 84⟩,
  ⟨1014, 1008, 0, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange1014J2Keys : erdos1011PriceS10A6L5StarRange1014J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1014J2Domain 1014 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1014J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1014J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1014J2 {R J : Nat}
    (hR : 1014 ≤ R ∧ R < 1015) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 852 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1014J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1014J2Keys erdos1011PriceS10A6L5StarRange1014J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1014J2
