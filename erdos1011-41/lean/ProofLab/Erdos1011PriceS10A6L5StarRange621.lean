import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange621Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange621Table : List Erdos1011PriceWitness := [
  ⟨621, 1, 8, 4, 52⟩,
  ⟨621, 4, 8, 6, 54⟩,
  ⟨621, 5, 8, 6, 86⟩,
  ⟨621, 8, 8, 6, 54⟩,
  ⟨621, 9, 8, 6, 86⟩,
  ⟨621, 32, 8, 8, 54⟩,
  ⟨621, 33, 8, 8, 86⟩,
  ⟨621, 36, 8, 8, 88⟩,
  ⟨621, 37, 8, 8, 106⟩,
  ⟨621, 40, 8, 8, 88⟩,
  ⟨621, 41, 8, 8, 106⟩,
  ⟨621, 64, 8, 8, 54⟩,
  ⟨621, 65, 8, 8, 86⟩,
  ⟨621, 68, 8, 8, 88⟩,
  ⟨621, 69, 8, 8, 106⟩,
  ⟨621, 72, 8, 8, 88⟩,
  ⟨621, 73, 8, 8, 106⟩,
  ⟨621, 96, 6, 10, 86⟩,
  ⟨621, 97, 6, 10, 102⟩,
  ⟨621, 100, 6, 10, 102⟩,
  ⟨621, 101, 6, 10, 108⟩,
  ⟨621, 104, 6, 10, 102⟩,
  ⟨621, 105, 6, 10, 108⟩,
  ⟨621, 512, 8, 8, 54⟩,
  ⟨621, 513, 8, 8, 86⟩,
  ⟨621, 516, 8, 8, 88⟩,
  ⟨621, 517, 8, 8, 106⟩,
  ⟨621, 520, 8, 8, 88⟩,
  ⟨621, 521, 8, 8, 106⟩,
  ⟨621, 544, 6, 10, 86⟩,
  ⟨621, 545, 6, 10, 102⟩,
  ⟨621, 548, 6, 10, 102⟩,
  ⟨621, 549, 6, 10, 108⟩,
  ⟨621, 552, 6, 10, 102⟩,
  ⟨621, 553, 6, 10, 108⟩,
  ⟨621, 576, 6, 10, 86⟩,
  ⟨621, 577, 6, 10, 102⟩,
  ⟨621, 580, 6, 10, 102⟩,
  ⟨621, 581, 6, 10, 108⟩,
  ⟨621, 584, 6, 10, 102⟩,
  ⟨621, 585, 6, 10, 108⟩,
  ⟨621, 608, 4, 12, 94⟩,
  ⟨621, 609, 4, 12, 100⟩,
  ⟨621, 612, 4, 12, 92⟩,
  ⟨621, 613, 4, 12, 90⟩,
  ⟨621, 616, 4, 12, 92⟩,
  ⟨621, 617, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange621Keys : erdos1011PriceS10A6L5StarRange621Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange621Domain 621 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange621Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange621Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange621 {R J : Nat}
    (hR : 621 ≤ R ∧ R < 622) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange621Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange621Keys erdos1011PriceS10A6L5StarRange621Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange621
