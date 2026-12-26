import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange250Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange250Table : List Erdos1011PriceWitness := [
  ⟨250, 2, 8, 4, 52⟩,
  ⟨250, 8, 8, 6, 54⟩,
  ⟨250, 10, 8, 6, 86⟩,
  ⟨250, 16, 8, 6, 54⟩,
  ⟨250, 18, 8, 6, 86⟩,
  ⟨250, 32, 8, 8, 54⟩,
  ⟨250, 34, 8, 8, 86⟩,
  ⟨250, 40, 8, 8, 88⟩,
  ⟨250, 42, 8, 8, 106⟩,
  ⟨250, 48, 8, 8, 88⟩,
  ⟨250, 50, 8, 8, 106⟩,
  ⟨250, 64, 8, 8, 54⟩,
  ⟨250, 66, 8, 8, 86⟩,
  ⟨250, 72, 8, 8, 88⟩,
  ⟨250, 74, 8, 8, 106⟩,
  ⟨250, 80, 8, 8, 88⟩,
  ⟨250, 82, 8, 8, 106⟩,
  ⟨250, 96, 6, 10, 86⟩,
  ⟨250, 98, 6, 10, 102⟩,
  ⟨250, 104, 6, 10, 102⟩,
  ⟨250, 106, 6, 10, 108⟩,
  ⟨250, 112, 6, 10, 102⟩,
  ⟨250, 114, 6, 10, 108⟩,
  ⟨250, 128, 8, 8, 54⟩,
  ⟨250, 130, 8, 8, 86⟩,
  ⟨250, 136, 8, 8, 88⟩,
  ⟨250, 138, 8, 8, 106⟩,
  ⟨250, 144, 8, 8, 88⟩,
  ⟨250, 146, 8, 8, 106⟩,
  ⟨250, 160, 6, 10, 86⟩,
  ⟨250, 162, 6, 10, 102⟩,
  ⟨250, 168, 6, 10, 102⟩,
  ⟨250, 170, 6, 10, 108⟩,
  ⟨250, 176, 6, 10, 102⟩,
  ⟨250, 178, 6, 10, 108⟩,
  ⟨250, 192, 6, 10, 86⟩,
  ⟨250, 194, 6, 10, 102⟩,
  ⟨250, 200, 6, 10, 102⟩,
  ⟨250, 202, 6, 10, 108⟩,
  ⟨250, 208, 6, 10, 102⟩,
  ⟨250, 210, 6, 10, 108⟩,
  ⟨250, 224, 4, 12, 94⟩,
  ⟨250, 226, 4, 12, 100⟩,
  ⟨250, 232, 4, 12, 92⟩,
  ⟨250, 234, 4, 12, 90⟩,
  ⟨250, 240, 4, 12, 92⟩,
  ⟨250, 242, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange250Keys : erdos1011PriceS10A6L5StarRange250Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange250Domain 250 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange250Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange250Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange250 {R J : Nat}
    (hR : 250 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange250Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange250Keys erdos1011PriceS10A6L5StarRange250Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange250
