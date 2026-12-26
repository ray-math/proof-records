import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange693Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange693Table : List Erdos1011PriceWitness := [
  ⟨693, 1, 8, 6, 54⟩,
  ⟨693, 4, 8, 4, 52⟩,
  ⟨693, 5, 8, 6, 86⟩,
  ⟨693, 16, 8, 6, 54⟩,
  ⟨693, 20, 8, 6, 86⟩,
  ⟨693, 32, 8, 8, 54⟩,
  ⟨693, 33, 8, 8, 88⟩,
  ⟨693, 36, 8, 8, 86⟩,
  ⟨693, 37, 8, 8, 106⟩,
  ⟨693, 48, 8, 8, 88⟩,
  ⟨693, 52, 8, 8, 106⟩,
  ⟨693, 128, 8, 8, 54⟩,
  ⟨693, 129, 8, 8, 88⟩,
  ⟨693, 132, 8, 8, 86⟩,
  ⟨693, 133, 8, 8, 106⟩,
  ⟨693, 144, 8, 8, 88⟩,
  ⟨693, 148, 8, 8, 106⟩,
  ⟨693, 160, 6, 10, 86⟩,
  ⟨693, 161, 6, 10, 102⟩,
  ⟨693, 164, 6, 10, 102⟩,
  ⟨693, 165, 6, 10, 108⟩,
  ⟨693, 176, 6, 10, 102⟩,
  ⟨693, 180, 6, 10, 108⟩,
  ⟨693, 512, 8, 8, 54⟩,
  ⟨693, 513, 8, 8, 88⟩,
  ⟨693, 516, 8, 8, 86⟩,
  ⟨693, 517, 8, 8, 106⟩,
  ⟨693, 528, 8, 8, 88⟩,
  ⟨693, 532, 8, 8, 106⟩,
  ⟨693, 544, 6, 10, 86⟩,
  ⟨693, 545, 6, 10, 102⟩,
  ⟨693, 548, 6, 10, 102⟩,
  ⟨693, 549, 6, 10, 108⟩,
  ⟨693, 560, 6, 10, 102⟩,
  ⟨693, 564, 6, 10, 108⟩,
  ⟨693, 640, 6, 10, 86⟩,
  ⟨693, 641, 6, 10, 102⟩,
  ⟨693, 644, 6, 10, 102⟩,
  ⟨693, 645, 6, 10, 108⟩,
  ⟨693, 656, 6, 10, 102⟩,
  ⟨693, 660, 6, 10, 108⟩,
  ⟨693, 672, 4, 12, 94⟩,
  ⟨693, 673, 4, 12, 92⟩,
  ⟨693, 676, 4, 12, 100⟩,
  ⟨693, 677, 4, 12, 90⟩,
  ⟨693, 688, 4, 12, 92⟩,
  ⟨693, 692, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange693Keys : erdos1011PriceS10A6L5StarRange693Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange693Domain 693 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange693Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange693Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange693 {R J : Nat}
    (hR : 693 ≤ R ∧ R < 694) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange693Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange693Keys erdos1011PriceS10A6L5StarRange693Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange693
