import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range685Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range685Table : List Erdos1011PriceWitness := [
  ⟨685, 1, 8, 4, 46⟩,
  ⟨685, 4, 6, 6, 48⟩,
  ⟨685, 5, 6, 6, 74⟩,
  ⟨685, 8, 6, 6, 48⟩,
  ⟨685, 9, 6, 6, 72⟩,
  ⟨685, 32, 8, 4, 46⟩,
  ⟨685, 33, 6, 4, 72⟩,
  ⟨685, 36, 6, 6, 72⟩,
  ⟨685, 37, 6, 6, 86⟩,
  ⟨685, 40, 6, 6, 74⟩,
  ⟨685, 41, 6, 6, 86⟩,
  ⟨685, 128, 8, 4, 46⟩,
  ⟨685, 129, 6, 6, 72⟩,
  ⟨685, 132, 6, 6, 72⟩,
  ⟨685, 133, 6, 6, 88⟩,
  ⟨685, 136, 6, 6, 72⟩,
  ⟨685, 137, 6, 6, 84⟩,
  ⟨685, 160, 6, 6, 72⟩,
  ⟨685, 161, 6, 6, 84⟩,
  ⟨685, 164, 6, 6, 84⟩,
  ⟨685, 165, 6, 6, 90⟩,
  ⟨685, 168, 6, 6, 88⟩,
  ⟨685, 169, 6, 6, 90⟩,
  ⟨685, 512, 6, 8, 42⟩,
  ⟨685, 513, 6, 8, 68⟩,
  ⟨685, 516, 4, 8, 64⟩,
  ⟨685, 517, 4, 8, 74⟩,
  ⟨685, 520, 4, 8, 64⟩,
  ⟨685, 521, 4, 8, 74⟩,
  ⟨685, 544, 6, 8, 68⟩,
  ⟨685, 545, 4, 8, 82⟩,
  ⟨685, 548, 4, 8, 74⟩,
  ⟨685, 549, 4, 8, 76⟩,
  ⟨685, 552, 4, 8, 74⟩,
  ⟨685, 553, 4, 8, 76⟩,
  ⟨685, 640, 6, 8, 68⟩,
  ⟨685, 641, 4, 8, 82⟩,
  ⟨685, 644, 4, 8, 74⟩,
  ⟨685, 645, 4, 8, 76⟩,
  ⟨685, 648, 4, 8, 74⟩,
  ⟨685, 649, 4, 8, 76⟩,
  ⟨685, 672, 4, 8, 82⟩,
  ⟨685, 673, 4, 8, 84⟩,
  ⟨685, 676, 4, 8, 76⟩,
  ⟨685, 680, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L9Range685Keys : erdos1011PriceS10A4L9Range685Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range685Domain 685 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range685Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range685Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range685 {R J : Nat}
    (hR : 685 ≤ R ∧ R < 686) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range685Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range685Keys erdos1011PriceS10A4L9Range685Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range685
