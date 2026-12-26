import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange685Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange685Table : List Erdos1011PriceWitness := [
  ⟨685, 1, 8, 4, 52⟩,
  ⟨685, 4, 8, 6, 54⟩,
  ⟨685, 5, 8, 6, 86⟩,
  ⟨685, 8, 8, 6, 54⟩,
  ⟨685, 9, 8, 6, 86⟩,
  ⟨685, 32, 8, 8, 54⟩,
  ⟨685, 33, 8, 8, 86⟩,
  ⟨685, 36, 8, 8, 88⟩,
  ⟨685, 37, 8, 8, 106⟩,
  ⟨685, 40, 8, 8, 88⟩,
  ⟨685, 41, 8, 8, 106⟩,
  ⟨685, 128, 8, 8, 54⟩,
  ⟨685, 129, 8, 8, 86⟩,
  ⟨685, 132, 8, 8, 88⟩,
  ⟨685, 133, 8, 8, 106⟩,
  ⟨685, 136, 8, 8, 88⟩,
  ⟨685, 137, 8, 8, 106⟩,
  ⟨685, 160, 6, 10, 86⟩,
  ⟨685, 161, 6, 10, 102⟩,
  ⟨685, 164, 6, 10, 102⟩,
  ⟨685, 165, 6, 10, 108⟩,
  ⟨685, 168, 6, 10, 102⟩,
  ⟨685, 169, 6, 10, 108⟩,
  ⟨685, 512, 8, 8, 54⟩,
  ⟨685, 513, 8, 8, 86⟩,
  ⟨685, 516, 8, 8, 88⟩,
  ⟨685, 517, 8, 8, 106⟩,
  ⟨685, 520, 8, 8, 88⟩,
  ⟨685, 521, 8, 8, 106⟩,
  ⟨685, 544, 6, 10, 86⟩,
  ⟨685, 545, 6, 10, 102⟩,
  ⟨685, 548, 6, 10, 102⟩,
  ⟨685, 549, 6, 10, 108⟩,
  ⟨685, 552, 6, 10, 102⟩,
  ⟨685, 553, 6, 10, 108⟩,
  ⟨685, 640, 6, 10, 86⟩,
  ⟨685, 641, 6, 10, 102⟩,
  ⟨685, 644, 6, 10, 102⟩,
  ⟨685, 645, 6, 10, 108⟩,
  ⟨685, 648, 6, 10, 102⟩,
  ⟨685, 649, 6, 10, 108⟩,
  ⟨685, 672, 4, 12, 94⟩,
  ⟨685, 673, 4, 12, 100⟩,
  ⟨685, 676, 4, 12, 92⟩,
  ⟨685, 677, 4, 12, 90⟩,
  ⟨685, 680, 4, 12, 92⟩,
  ⟨685, 681, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange685Keys : erdos1011PriceS10A6L5StarRange685Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange685Domain 685 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange685Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange685Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange685 {R J : Nat}
    (hR : 685 ≤ R ∧ R < 686) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange685Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange685Keys erdos1011PriceS10A6L5StarRange685Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange685
