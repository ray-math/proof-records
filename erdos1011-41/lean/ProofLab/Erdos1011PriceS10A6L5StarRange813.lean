import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange813Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange813Table : List Erdos1011PriceWitness := [
  ⟨813, 1, 8, 4, 52⟩,
  ⟨813, 4, 8, 6, 54⟩,
  ⟨813, 5, 8, 6, 86⟩,
  ⟨813, 8, 8, 6, 54⟩,
  ⟨813, 9, 8, 6, 86⟩,
  ⟨813, 32, 8, 8, 54⟩,
  ⟨813, 33, 8, 8, 86⟩,
  ⟨813, 36, 8, 8, 88⟩,
  ⟨813, 37, 8, 8, 106⟩,
  ⟨813, 40, 8, 8, 88⟩,
  ⟨813, 41, 8, 8, 106⟩,
  ⟨813, 256, 8, 8, 54⟩,
  ⟨813, 257, 8, 8, 86⟩,
  ⟨813, 260, 8, 8, 88⟩,
  ⟨813, 261, 8, 8, 106⟩,
  ⟨813, 264, 8, 8, 88⟩,
  ⟨813, 265, 8, 8, 106⟩,
  ⟨813, 288, 6, 10, 86⟩,
  ⟨813, 289, 6, 10, 102⟩,
  ⟨813, 292, 6, 10, 102⟩,
  ⟨813, 293, 6, 10, 108⟩,
  ⟨813, 296, 6, 10, 102⟩,
  ⟨813, 297, 6, 10, 108⟩,
  ⟨813, 512, 8, 8, 54⟩,
  ⟨813, 513, 8, 8, 86⟩,
  ⟨813, 516, 8, 8, 88⟩,
  ⟨813, 517, 8, 8, 106⟩,
  ⟨813, 520, 8, 8, 88⟩,
  ⟨813, 521, 8, 8, 106⟩,
  ⟨813, 544, 6, 10, 86⟩,
  ⟨813, 545, 6, 10, 102⟩,
  ⟨813, 548, 6, 10, 102⟩,
  ⟨813, 549, 6, 10, 108⟩,
  ⟨813, 552, 6, 10, 102⟩,
  ⟨813, 553, 6, 10, 108⟩,
  ⟨813, 768, 6, 10, 86⟩,
  ⟨813, 769, 6, 10, 102⟩,
  ⟨813, 772, 6, 10, 102⟩,
  ⟨813, 773, 6, 10, 108⟩,
  ⟨813, 776, 6, 10, 102⟩,
  ⟨813, 777, 6, 10, 108⟩,
  ⟨813, 800, 4, 12, 94⟩,
  ⟨813, 801, 4, 12, 100⟩,
  ⟨813, 804, 4, 12, 92⟩,
  ⟨813, 805, 4, 12, 90⟩,
  ⟨813, 808, 4, 12, 92⟩,
  ⟨813, 809, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange813Keys : erdos1011PriceS10A6L5StarRange813Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange813Domain 813 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange813Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange813Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange813 {R J : Nat}
    (hR : 813 ≤ R ∧ R < 814) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange813Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange813Keys erdos1011PriceS10A6L5StarRange813Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange813
