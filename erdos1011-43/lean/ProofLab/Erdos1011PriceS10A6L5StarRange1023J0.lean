import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1023J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 229))
def erdos1011PriceS10A6L5StarRange1023J0Table : List Erdos1011PriceWitness := [
  ⟨1023, 1, 2, 2, 20⟩,
  ⟨1023, 2, 2, 2, 20⟩,
  ⟨1023, 4, 2, 2, 20⟩,
  ⟨1023, 5, 2, 4, 40⟩,
  ⟨1023, 8, 2, 2, 20⟩,
  ⟨1023, 9, 2, 4, 40⟩,
  ⟨1023, 10, 2, 4, 40⟩,
  ⟨1023, 16, 2, 2, 20⟩,
  ⟨1023, 18, 2, 4, 40⟩,
  ⟨1023, 20, 2, 4, 40⟩,
  ⟨1023, 32, 2, 2, 20⟩,
  ⟨1023, 33, 2, 4, 40⟩,
  ⟨1023, 34, 2, 4, 40⟩,
  ⟨1023, 36, 2, 4, 40⟩,
  ⟨1023, 37, 2, 6, 60⟩,
  ⟨1023, 40, 2, 4, 40⟩,
  ⟨1023, 41, 2, 6, 60⟩,
  ⟨1023, 42, 2, 6, 60⟩,
  ⟨1023, 48, 2, 4, 40⟩,
  ⟨1023, 50, 2, 6, 60⟩,
  ⟨1023, 52, 2, 6, 60⟩,
  ⟨1023, 64, 2, 2, 20⟩,
  ⟨1023, 65, 2, 4, 40⟩,
  ⟨1023, 66, 2, 4, 40⟩,
  ⟨1023, 68, 2, 4, 40⟩,
  ⟨1023, 69, 2, 6, 60⟩,
  ⟨1023, 72, 2, 4, 40⟩,
  ⟨1023, 73, 2, 6, 60⟩,
  ⟨1023, 74, 2, 6, 60⟩,
  ⟨1023, 80, 2, 4, 40⟩,
  ⟨1023, 82, 2, 6, 60⟩,
  ⟨1023, 84, 2, 6, 60⟩,
  ⟨1023, 96, 2, 4, 40⟩,
  ⟨1023, 97, 2, 6, 60⟩,
  ⟨1023, 98, 2, 6, 60⟩,
  ⟨1023, 100, 2, 6, 60⟩,
  ⟨1023, 101, 2, 8, 80⟩,
  ⟨1023, 104, 2, 6, 60⟩,
  ⟨1023, 105, 2, 8, 80⟩,
  ⟨1023, 106, 2, 8, 80⟩,
  ⟨1023, 112, 2, 6, 60⟩,
  ⟨1023, 114, 2, 8, 80⟩,
  ⟨1023, 116, 2, 8, 80⟩,
  ⟨1023, 128, 2, 2, 20⟩,
  ⟨1023, 129, 2, 4, 40⟩,
  ⟨1023, 130, 2, 4, 40⟩,
  ⟨1023, 132, 2, 4, 40⟩,
  ⟨1023, 133, 2, 6, 60⟩,
  ⟨1023, 136, 2, 4, 40⟩,
  ⟨1023, 137, 2, 6, 60⟩,
  ⟨1023, 138, 2, 6, 60⟩,
  ⟨1023, 144, 2, 4, 40⟩,
  ⟨1023, 146, 2, 6, 60⟩,
  ⟨1023, 148, 2, 6, 60⟩,
  ⟨1023, 160, 2, 4, 40⟩,
  ⟨1023, 161, 2, 6, 60⟩,
  ⟨1023, 162, 2, 6, 60⟩,
  ⟨1023, 164, 2, 6, 60⟩,
  ⟨1023, 165, 2, 8, 80⟩,
  ⟨1023, 168, 2, 6, 60⟩,
  ⟨1023, 169, 2, 8, 80⟩,
  ⟨1023, 170, 2, 8, 80⟩,
  ⟨1023, 176, 2, 6, 60⟩,
  ⟨1023, 178, 2, 8, 80⟩,
  ⟨1023, 180, 2, 8, 80⟩,
  ⟨1023, 192, 2, 4, 40⟩,
  ⟨1023, 193, 2, 6, 60⟩,
  ⟨1023, 194, 2, 6, 60⟩,
  ⟨1023, 196, 2, 6, 60⟩,
  ⟨1023, 197, 2, 8, 80⟩,
  ⟨1023, 200, 2, 6, 60⟩,
  ⟨1023, 201, 2, 8, 80⟩,
  ⟨1023, 202, 2, 8, 80⟩,
  ⟨1023, 208, 2, 6, 60⟩,
  ⟨1023, 210, 2, 8, 80⟩,
  ⟨1023, 212, 2, 8, 80⟩,
  ⟨1023, 224, 2, 6, 60⟩,
  ⟨1023, 225, 2, 8, 80⟩,
  ⟨1023, 226, 2, 8, 80⟩,
  ⟨1023, 228, 2, 8, 80⟩]

theorem erdos1011PriceS10A6L5StarRange1023J0Keys : erdos1011PriceS10A6L5StarRange1023J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1023J0Domain 1023 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1023J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1023J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1023J0 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 229)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1023J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1023J0Keys erdos1011PriceS10A6L5StarRange1023J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1023J0
