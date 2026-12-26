import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range411Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range411Table : List Erdos1011PriceWitness := [
  ⟨411, 1, 8, 8, 48⟩,
  ⟨411, 2, 8, 6, 48⟩,
  ⟨411, 8, 8, 6, 48⟩,
  ⟨411, 9, 8, 8, 80⟩,
  ⟨411, 10, 8, 8, 80⟩,
  ⟨411, 16, 8, 8, 48⟩,
  ⟨411, 18, 8, 8, 80⟩,
  ⟨411, 128, 8, 8, 48⟩,
  ⟨411, 129, 8, 8, 80⟩,
  ⟨411, 130, 8, 8, 80⟩,
  ⟨411, 136, 8, 8, 80⟩,
  ⟨411, 137, 6, 8, 96⟩,
  ⟨411, 138, 8, 8, 96⟩,
  ⟨411, 144, 8, 8, 80⟩,
  ⟨411, 146, 6, 8, 96⟩,
  ⟨411, 256, 8, 8, 48⟩,
  ⟨411, 257, 8, 8, 80⟩,
  ⟨411, 258, 8, 8, 80⟩,
  ⟨411, 264, 8, 8, 80⟩,
  ⟨411, 265, 6, 8, 96⟩,
  ⟨411, 266, 8, 8, 96⟩,
  ⟨411, 272, 8, 8, 80⟩,
  ⟨411, 274, 6, 8, 96⟩,
  ⟨411, 384, 8, 8, 80⟩,
  ⟨411, 385, 6, 8, 90⟩,
  ⟨411, 386, 6, 8, 96⟩,
  ⟨411, 392, 6, 8, 96⟩,
  ⟨411, 393, 6, 8, 90⟩,
  ⟨411, 394, 6, 8, 96⟩,
  ⟨411, 400, 6, 8, 90⟩,
  ⟨411, 402, 6, 8, 90⟩,
  ⟨412, 4, 8, 8, 40⟩,
  ⟨412, 8, 8, 8, 40⟩,
  ⟨412, 16, 8, 8, 40⟩,
  ⟨412, 20, 8, 8, 64⟩,
  ⟨412, 128, 8, 8, 40⟩,
  ⟨412, 132, 8, 8, 64⟩,
  ⟨412, 136, 8, 8, 64⟩,
  ⟨412, 144, 8, 8, 64⟩,
  ⟨412, 148, 8, 8, 72⟩,
  ⟨412, 256, 8, 8, 40⟩,
  ⟨412, 260, 8, 8, 64⟩,
  ⟨412, 264, 8, 8, 64⟩,
  ⟨412, 272, 8, 8, 64⟩,
  ⟨412, 276, 8, 8, 72⟩,
  ⟨412, 384, 8, 8, 64⟩,
  ⟨412, 388, 8, 8, 72⟩,
  ⟨412, 392, 8, 8, 72⟩,
  ⟨412, 400, 8, 8, 72⟩,
  ⟨412, 404, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range411Keys : erdos1011PriceS10A4L5Range411Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range411Domain 411 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range411Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range411Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range411 {R J : Nat}
    (hR : 411 ≤ R ∧ R < 413) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range411Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range411Keys erdos1011PriceS10A4L5Range411Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range411
