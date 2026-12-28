import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range826Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range826Table : List Erdos1011PriceWitness := [
  ⟨826, 2, 8, 4, 46⟩,
  ⟨826, 8, 8, 6, 48⟩,
  ⟨826, 10, 8, 6, 80⟩,
  ⟨826, 16, 8, 6, 48⟩,
  ⟨826, 18, 8, 6, 80⟩,
  ⟨826, 32, 8, 8, 48⟩,
  ⟨826, 34, 8, 8, 80⟩,
  ⟨826, 40, 8, 8, 80⟩,
  ⟨826, 42, 6, 8, 96⟩,
  ⟨826, 48, 8, 8, 80⟩,
  ⟨826, 50, 6, 8, 96⟩,
  ⟨826, 256, 8, 8, 48⟩,
  ⟨826, 258, 8, 8, 80⟩,
  ⟨826, 264, 8, 8, 80⟩,
  ⟨826, 266, 6, 8, 96⟩,
  ⟨826, 272, 8, 8, 80⟩,
  ⟨826, 274, 6, 8, 96⟩,
  ⟨826, 288, 6, 8, 76⟩,
  ⟨826, 290, 6, 8, 90⟩,
  ⟨826, 296, 6, 8, 88⟩,
  ⟨826, 298, 6, 8, 90⟩,
  ⟨826, 304, 6, 8, 88⟩,
  ⟨826, 306, 6, 8, 90⟩,
  ⟨826, 512, 8, 8, 48⟩,
  ⟨826, 514, 8, 8, 80⟩,
  ⟨826, 520, 8, 8, 80⟩,
  ⟨826, 522, 6, 8, 96⟩,
  ⟨826, 528, 8, 8, 80⟩,
  ⟨826, 530, 6, 8, 96⟩,
  ⟨826, 544, 6, 8, 76⟩,
  ⟨826, 546, 6, 8, 90⟩,
  ⟨826, 552, 6, 8, 88⟩,
  ⟨826, 554, 6, 8, 90⟩,
  ⟨826, 560, 6, 8, 88⟩,
  ⟨826, 562, 6, 8, 90⟩,
  ⟨826, 768, 6, 8, 76⟩,
  ⟨826, 770, 6, 8, 90⟩,
  ⟨826, 776, 6, 8, 88⟩,
  ⟨826, 778, 6, 8, 90⟩,
  ⟨826, 784, 6, 8, 88⟩,
  ⟨826, 786, 6, 8, 90⟩,
  ⟨826, 800, 4, 8, 82⟩,
  ⟨826, 802, 4, 8, 84⟩,
  ⟨826, 808, 4, 8, 76⟩,
  ⟨826, 816, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range826Keys : erdos1011PriceS10A4L5Range826Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range826Domain 826 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range826Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range826Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range826 {R J : Nat}
    (hR : 826 ≤ R ∧ R < 827) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range826Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range826Keys erdos1011PriceS10A4L5Range826Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range826
