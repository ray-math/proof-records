import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange685Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange685Table : List Erdos1011PriceWitness := [
  ⟨685, 1, 8, 4, 50⟩,
  ⟨685, 4, 8, 6, 52⟩,
  ⟨685, 5, 8, 6, 84⟩,
  ⟨685, 8, 8, 6, 52⟩,
  ⟨685, 9, 8, 6, 82⟩,
  ⟨685, 32, 8, 4, 50⟩,
  ⟨685, 33, 8, 6, 80⟩,
  ⟨685, 36, 8, 6, 82⟩,
  ⟨685, 37, 8, 6, 100⟩,
  ⟨685, 40, 8, 6, 84⟩,
  ⟨685, 41, 8, 6, 100⟩,
  ⟨685, 128, 8, 8, 52⟩,
  ⟨685, 129, 6, 8, 82⟩,
  ⟨685, 132, 6, 8, 82⟩,
  ⟨685, 133, 6, 8, 98⟩,
  ⟨685, 136, 6, 8, 82⟩,
  ⟨685, 137, 6, 8, 96⟩,
  ⟨685, 160, 6, 8, 82⟩,
  ⟨685, 161, 6, 8, 96⟩,
  ⟨685, 164, 6, 8, 96⟩,
  ⟨685, 165, 6, 8, 102⟩,
  ⟨685, 168, 6, 8, 98⟩,
  ⟨685, 169, 6, 8, 102⟩,
  ⟨685, 512, 8, 8, 52⟩,
  ⟨685, 513, 6, 8, 82⟩,
  ⟨685, 516, 6, 8, 82⟩,
  ⟨685, 517, 6, 8, 98⟩,
  ⟨685, 520, 6, 8, 82⟩,
  ⟨685, 521, 6, 8, 96⟩,
  ⟨685, 544, 6, 8, 82⟩,
  ⟨685, 545, 6, 8, 96⟩,
  ⟨685, 548, 6, 8, 96⟩,
  ⟨685, 549, 6, 8, 102⟩,
  ⟨685, 552, 6, 8, 98⟩,
  ⟨685, 553, 6, 8, 102⟩,
  ⟨685, 640, 6, 10, 74⟩,
  ⟨685, 641, 4, 10, 90⟩,
  ⟨685, 644, 4, 10, 84⟩,
  ⟨685, 645, 4, 10, 90⟩,
  ⟨685, 648, 4, 10, 84⟩,
  ⟨685, 649, 4, 10, 88⟩,
  ⟨685, 672, 4, 10, 90⟩,
  ⟨685, 673, 4, 10, 94⟩,
  ⟨685, 676, 4, 10, 88⟩,
  ⟨685, 677, 4, 10, 88⟩,
  ⟨685, 680, 4, 10, 90⟩,
  ⟨685, 681, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange685Keys : erdos1011PriceS10A6L7EdgeRange685Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange685Domain 685 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange685Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange685Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange685 {R J : Nat}
    (hR : 685 ≤ R ∧ R < 686) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange685Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange685Keys erdos1011PriceS10A6L7EdgeRange685Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange685
