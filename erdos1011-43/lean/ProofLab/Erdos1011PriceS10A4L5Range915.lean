import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range915Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range915Table : List Erdos1011PriceWitness := [
  ⟨915, 1, 8, 8, 48⟩,
  ⟨915, 2, 8, 6, 48⟩,
  ⟨915, 16, 8, 6, 48⟩,
  ⟨915, 18, 6, 8, 80⟩,
  ⟨915, 128, 8, 8, 48⟩,
  ⟨915, 129, 6, 8, 76⟩,
  ⟨915, 130, 6, 8, 78⟩,
  ⟨915, 144, 6, 8, 78⟩,
  ⟨915, 146, 6, 8, 90⟩,
  ⟨915, 256, 8, 8, 48⟩,
  ⟨915, 257, 6, 8, 76⟩,
  ⟨915, 258, 6, 8, 78⟩,
  ⟨915, 272, 6, 8, 78⟩,
  ⟨915, 274, 6, 8, 90⟩,
  ⟨915, 384, 6, 8, 76⟩,
  ⟨915, 385, 6, 8, 86⟩,
  ⟨915, 386, 6, 8, 88⟩,
  ⟨915, 400, 6, 8, 88⟩,
  ⟨915, 402, 6, 8, 88⟩,
  ⟨915, 512, 8, 8, 48⟩,
  ⟨915, 513, 6, 8, 76⟩,
  ⟨915, 514, 6, 8, 78⟩,
  ⟨915, 528, 6, 8, 78⟩,
  ⟨915, 530, 6, 8, 90⟩,
  ⟨915, 640, 6, 8, 76⟩,
  ⟨915, 641, 6, 8, 86⟩,
  ⟨915, 642, 6, 8, 88⟩,
  ⟨915, 656, 6, 8, 88⟩,
  ⟨915, 658, 6, 8, 88⟩,
  ⟨915, 768, 6, 8, 76⟩,
  ⟨915, 769, 6, 8, 86⟩,
  ⟨915, 770, 6, 8, 88⟩,
  ⟨915, 784, 6, 8, 88⟩,
  ⟨915, 786, 6, 8, 88⟩,
  ⟨915, 896, 6, 8, 86⟩,
  ⟨915, 897, 4, 8, 84⟩,
  ⟨915, 898, 6, 8, 86⟩,
  ⟨915, 912, 6, 8, 86⟩,
  ⟨916, 4, 8, 6, 40⟩,
  ⟨916, 16, 8, 6, 40⟩,
  ⟨916, 20, 8, 8, 64⟩,
  ⟨916, 128, 8, 8, 40⟩,
  ⟨916, 132, 8, 8, 64⟩,
  ⟨916, 144, 8, 8, 64⟩,
  ⟨916, 148, 8, 8, 72⟩,
  ⟨916, 256, 8, 8, 40⟩,
  ⟨916, 260, 8, 8, 64⟩,
  ⟨916, 272, 8, 8, 64⟩,
  ⟨916, 276, 8, 8, 72⟩,
  ⟨916, 384, 8, 8, 64⟩,
  ⟨916, 388, 8, 8, 72⟩,
  ⟨916, 400, 8, 8, 72⟩,
  ⟨916, 404, 8, 8, 64⟩,
  ⟨916, 512, 8, 8, 40⟩,
  ⟨916, 516, 8, 8, 64⟩,
  ⟨916, 528, 8, 8, 64⟩,
  ⟨916, 532, 8, 8, 72⟩,
  ⟨916, 640, 8, 8, 64⟩,
  ⟨916, 644, 8, 8, 72⟩,
  ⟨916, 656, 8, 8, 72⟩,
  ⟨916, 660, 8, 8, 64⟩,
  ⟨916, 768, 8, 8, 64⟩,
  ⟨916, 772, 8, 8, 72⟩,
  ⟨916, 784, 8, 8, 72⟩,
  ⟨916, 788, 8, 8, 64⟩,
  ⟨916, 896, 6, 8, 64⟩,
  ⟨916, 900, 4, 8, 58⟩,
  ⟨916, 912, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range915Keys : erdos1011PriceS10A4L5Range915Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range915Domain 915 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range915Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range915Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range915 {R J : Nat}
    (hR : 915 ≤ R ∧ R < 917) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range915Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range915Keys erdos1011PriceS10A4L5Range915Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range915
