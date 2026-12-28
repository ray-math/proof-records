import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range824Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range824Table : List Erdos1011PriceWitness := [
  ⟨824, 8, 8, 8, 40⟩,
  ⟨824, 16, 8, 8, 40⟩,
  ⟨824, 32, 8, 8, 40⟩,
  ⟨824, 40, 8, 8, 64⟩,
  ⟨824, 48, 8, 8, 64⟩,
  ⟨824, 256, 8, 8, 40⟩,
  ⟨824, 264, 8, 8, 64⟩,
  ⟨824, 272, 8, 8, 64⟩,
  ⟨824, 288, 8, 8, 64⟩,
  ⟨824, 296, 8, 8, 72⟩,
  ⟨824, 304, 8, 8, 72⟩,
  ⟨824, 512, 8, 8, 40⟩,
  ⟨824, 520, 8, 8, 64⟩,
  ⟨824, 528, 8, 8, 64⟩,
  ⟨824, 544, 8, 8, 64⟩,
  ⟨824, 552, 8, 8, 72⟩,
  ⟨824, 560, 8, 8, 72⟩,
  ⟨824, 768, 8, 8, 64⟩,
  ⟨824, 776, 8, 8, 72⟩,
  ⟨824, 784, 8, 8, 72⟩,
  ⟨824, 800, 6, 8, 68⟩,
  ⟨824, 808, 6, 8, 60⟩,
  ⟨824, 816, 6, 8, 60⟩,
  ⟨825, 1, 8, 6, 48⟩,
  ⟨825, 8, 8, 6, 48⟩,
  ⟨825, 9, 6, 8, 80⟩,
  ⟨825, 16, 8, 8, 48⟩,
  ⟨825, 32, 8, 8, 48⟩,
  ⟨825, 33, 6, 8, 78⟩,
  ⟨825, 40, 6, 8, 78⟩,
  ⟨825, 41, 6, 8, 90⟩,
  ⟨825, 48, 6, 8, 76⟩,
  ⟨825, 256, 8, 8, 48⟩,
  ⟨825, 257, 6, 8, 78⟩,
  ⟨825, 264, 6, 8, 78⟩,
  ⟨825, 265, 6, 8, 90⟩,
  ⟨825, 272, 6, 8, 76⟩,
  ⟨825, 288, 6, 8, 76⟩,
  ⟨825, 289, 6, 8, 88⟩,
  ⟨825, 296, 6, 8, 88⟩,
  ⟨825, 297, 6, 8, 88⟩,
  ⟨825, 304, 6, 8, 86⟩,
  ⟨825, 512, 8, 8, 48⟩,
  ⟨825, 513, 6, 8, 78⟩,
  ⟨825, 520, 6, 8, 78⟩,
  ⟨825, 521, 6, 8, 90⟩,
  ⟨825, 528, 6, 8, 76⟩,
  ⟨825, 544, 6, 8, 76⟩,
  ⟨825, 545, 6, 8, 88⟩,
  ⟨825, 552, 6, 8, 88⟩,
  ⟨825, 553, 6, 8, 88⟩,
  ⟨825, 560, 6, 8, 86⟩,
  ⟨825, 768, 6, 8, 76⟩,
  ⟨825, 769, 6, 8, 88⟩,
  ⟨825, 776, 6, 8, 88⟩,
  ⟨825, 777, 6, 8, 88⟩,
  ⟨825, 784, 6, 8, 86⟩,
  ⟨825, 800, 6, 8, 86⟩,
  ⟨825, 801, 6, 8, 86⟩,
  ⟨825, 808, 6, 8, 86⟩,
  ⟨825, 816, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range824Keys : erdos1011PriceS10A4L5Range824Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range824Domain 824 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range824Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range824Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range824 {R J : Nat}
    (hR : 824 ≤ R ∧ R < 826) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range824Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range824Keys erdos1011PriceS10A4L5Range824Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range824
