import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range792Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range792Table : List Erdos1011PriceWitness := [
  ⟨792, 8, 8, 8, 32⟩,
  ⟨792, 16, 8, 8, 32⟩,
  ⟨792, 256, 8, 8, 32⟩,
  ⟨792, 264, 8, 8, 48⟩,
  ⟨792, 272, 8, 8, 48⟩,
  ⟨792, 512, 8, 8, 32⟩,
  ⟨792, 520, 8, 8, 48⟩,
  ⟨792, 528, 8, 8, 48⟩,
  ⟨792, 768, 8, 8, 48⟩,
  ⟨792, 776, 8, 8, 48⟩,
  ⟨792, 784, 8, 8, 48⟩,
  ⟨793, 1, 8, 8, 40⟩,
  ⟨793, 8, 8, 8, 40⟩,
  ⟨793, 9, 8, 8, 64⟩,
  ⟨793, 16, 8, 8, 40⟩,
  ⟨793, 256, 8, 8, 40⟩,
  ⟨793, 257, 8, 8, 64⟩,
  ⟨793, 264, 8, 8, 64⟩,
  ⟨793, 265, 8, 8, 72⟩,
  ⟨793, 272, 8, 8, 64⟩,
  ⟨793, 512, 8, 8, 40⟩,
  ⟨793, 513, 8, 8, 64⟩,
  ⟨793, 520, 8, 8, 64⟩,
  ⟨793, 521, 8, 8, 72⟩,
  ⟨793, 528, 8, 8, 64⟩,
  ⟨793, 768, 8, 8, 64⟩,
  ⟨793, 769, 8, 8, 72⟩,
  ⟨793, 776, 8, 8, 72⟩,
  ⟨793, 777, 8, 8, 64⟩,
  ⟨793, 784, 8, 8, 72⟩,
  ⟨794, 2, 8, 6, 40⟩,
  ⟨794, 8, 8, 8, 40⟩,
  ⟨794, 10, 8, 8, 64⟩,
  ⟨794, 16, 8, 8, 40⟩,
  ⟨794, 18, 8, 8, 64⟩,
  ⟨794, 256, 8, 8, 40⟩,
  ⟨794, 258, 8, 8, 64⟩,
  ⟨794, 264, 8, 8, 64⟩,
  ⟨794, 266, 8, 8, 72⟩,
  ⟨794, 272, 8, 8, 64⟩,
  ⟨794, 274, 8, 8, 72⟩,
  ⟨794, 512, 8, 8, 40⟩,
  ⟨794, 514, 8, 8, 64⟩,
  ⟨794, 520, 8, 8, 64⟩,
  ⟨794, 522, 8, 8, 72⟩,
  ⟨794, 528, 8, 8, 64⟩,
  ⟨794, 530, 8, 8, 72⟩,
  ⟨794, 768, 8, 8, 64⟩,
  ⟨794, 770, 8, 8, 72⟩,
  ⟨794, 776, 6, 8, 70⟩,
  ⟨794, 778, 6, 8, 64⟩,
  ⟨794, 784, 6, 8, 70⟩,
  ⟨794, 786, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range792Keys : erdos1011PriceS10A4L5Range792Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range792Domain 792 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range792Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range792Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range792 {R J : Nat}
    (hR : 792 ≤ R ∧ R < 795) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range792Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range792Keys erdos1011PriceS10A4L5Range792Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range792
