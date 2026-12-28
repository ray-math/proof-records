import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range691Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range691Table : List Erdos1011PriceWitness := [
  ⟨691, 1, 8, 8, 48⟩,
  ⟨691, 2, 8, 6, 48⟩,
  ⟨691, 16, 8, 6, 48⟩,
  ⟨691, 18, 6, 8, 80⟩,
  ⟨691, 32, 8, 8, 48⟩,
  ⟨691, 33, 6, 8, 76⟩,
  ⟨691, 34, 6, 8, 78⟩,
  ⟨691, 48, 6, 8, 78⟩,
  ⟨691, 50, 6, 8, 90⟩,
  ⟨691, 128, 8, 8, 48⟩,
  ⟨691, 129, 6, 8, 76⟩,
  ⟨691, 130, 6, 8, 78⟩,
  ⟨691, 144, 6, 8, 78⟩,
  ⟨691, 146, 6, 8, 90⟩,
  ⟨691, 160, 6, 8, 76⟩,
  ⟨691, 161, 6, 8, 86⟩,
  ⟨691, 162, 6, 8, 88⟩,
  ⟨691, 176, 6, 8, 88⟩,
  ⟨691, 178, 6, 8, 88⟩,
  ⟨691, 512, 8, 8, 48⟩,
  ⟨691, 513, 6, 8, 76⟩,
  ⟨691, 514, 6, 8, 78⟩,
  ⟨691, 528, 6, 8, 78⟩,
  ⟨691, 530, 6, 8, 90⟩,
  ⟨691, 544, 6, 8, 76⟩,
  ⟨691, 545, 6, 8, 86⟩,
  ⟨691, 546, 6, 8, 88⟩,
  ⟨691, 560, 6, 8, 88⟩,
  ⟨691, 562, 6, 8, 88⟩,
  ⟨691, 640, 6, 8, 76⟩,
  ⟨691, 641, 6, 8, 86⟩,
  ⟨691, 642, 6, 8, 88⟩,
  ⟨691, 656, 6, 8, 88⟩,
  ⟨691, 658, 6, 8, 88⟩,
  ⟨691, 672, 6, 8, 86⟩,
  ⟨691, 673, 4, 8, 84⟩,
  ⟨691, 674, 6, 8, 86⟩,
  ⟨691, 688, 6, 8, 86⟩,
  ⟨692, 4, 8, 6, 40⟩,
  ⟨692, 16, 8, 6, 40⟩,
  ⟨692, 20, 8, 8, 64⟩,
  ⟨692, 32, 8, 8, 40⟩,
  ⟨692, 36, 8, 8, 64⟩,
  ⟨692, 48, 8, 8, 64⟩,
  ⟨692, 52, 8, 8, 72⟩,
  ⟨692, 128, 8, 8, 40⟩,
  ⟨692, 132, 8, 8, 64⟩,
  ⟨692, 144, 8, 8, 64⟩,
  ⟨692, 148, 8, 8, 72⟩,
  ⟨692, 160, 8, 8, 64⟩,
  ⟨692, 164, 8, 8, 72⟩,
  ⟨692, 176, 8, 8, 72⟩,
  ⟨692, 180, 8, 8, 64⟩,
  ⟨692, 512, 8, 8, 40⟩,
  ⟨692, 516, 8, 8, 64⟩,
  ⟨692, 528, 8, 8, 64⟩,
  ⟨692, 532, 8, 8, 72⟩,
  ⟨692, 544, 8, 8, 64⟩,
  ⟨692, 548, 8, 8, 72⟩,
  ⟨692, 560, 8, 8, 72⟩,
  ⟨692, 564, 8, 8, 64⟩,
  ⟨692, 640, 8, 8, 64⟩,
  ⟨692, 644, 8, 8, 72⟩,
  ⟨692, 656, 8, 8, 72⟩,
  ⟨692, 660, 8, 8, 64⟩,
  ⟨692, 672, 6, 8, 64⟩,
  ⟨692, 676, 4, 8, 58⟩,
  ⟨692, 688, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range691Keys : erdos1011PriceS10A4L5Range691Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range691Domain 691 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range691Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range691Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range691 {R J : Nat}
    (hR : 691 ≤ R ∧ R < 693) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range691Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range691Keys erdos1011PriceS10A4L5Range691Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range691
