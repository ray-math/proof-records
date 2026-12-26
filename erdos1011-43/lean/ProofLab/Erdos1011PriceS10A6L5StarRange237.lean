import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange237Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange237Table : List Erdos1011PriceWitness := [
  ⟨237, 1, 8, 4, 52⟩,
  ⟨237, 4, 8, 6, 54⟩,
  ⟨237, 5, 8, 6, 86⟩,
  ⟨237, 8, 8, 6, 54⟩,
  ⟨237, 9, 8, 6, 86⟩,
  ⟨237, 32, 8, 8, 54⟩,
  ⟨237, 33, 8, 8, 86⟩,
  ⟨237, 36, 8, 8, 88⟩,
  ⟨237, 37, 8, 8, 106⟩,
  ⟨237, 40, 8, 8, 88⟩,
  ⟨237, 41, 8, 8, 106⟩,
  ⟨237, 64, 8, 8, 54⟩,
  ⟨237, 65, 8, 8, 86⟩,
  ⟨237, 68, 8, 8, 88⟩,
  ⟨237, 69, 8, 8, 106⟩,
  ⟨237, 72, 8, 8, 88⟩,
  ⟨237, 73, 8, 8, 106⟩,
  ⟨237, 96, 6, 10, 86⟩,
  ⟨237, 97, 6, 10, 102⟩,
  ⟨237, 100, 6, 10, 102⟩,
  ⟨237, 101, 6, 10, 108⟩,
  ⟨237, 104, 6, 10, 102⟩,
  ⟨237, 105, 6, 10, 108⟩,
  ⟨237, 128, 8, 8, 54⟩,
  ⟨237, 129, 8, 8, 86⟩,
  ⟨237, 132, 8, 8, 88⟩,
  ⟨237, 133, 8, 8, 106⟩,
  ⟨237, 136, 8, 8, 88⟩,
  ⟨237, 137, 8, 8, 106⟩,
  ⟨237, 160, 6, 10, 86⟩,
  ⟨237, 161, 6, 10, 102⟩,
  ⟨237, 164, 6, 10, 102⟩,
  ⟨237, 165, 6, 10, 108⟩,
  ⟨237, 168, 6, 10, 102⟩,
  ⟨237, 169, 6, 10, 108⟩,
  ⟨237, 192, 6, 10, 86⟩,
  ⟨237, 193, 6, 10, 102⟩,
  ⟨237, 196, 6, 10, 102⟩,
  ⟨237, 197, 6, 10, 108⟩,
  ⟨237, 200, 6, 10, 102⟩,
  ⟨237, 201, 6, 10, 108⟩,
  ⟨237, 224, 4, 12, 94⟩,
  ⟨237, 225, 4, 12, 100⟩,
  ⟨237, 228, 4, 12, 92⟩,
  ⟨237, 229, 4, 12, 90⟩,
  ⟨237, 232, 4, 12, 92⟩,
  ⟨237, 233, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange237Keys : erdos1011PriceS10A6L5StarRange237Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange237Domain 237 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange237Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange237Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange237 {R J : Nat}
    (hR : 237 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange237Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange237Keys erdos1011PriceS10A6L5StarRange237Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange237
