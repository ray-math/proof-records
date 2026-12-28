import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range457Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range457Table : List Erdos1011PriceWitness := [
  ⟨457, 1, 8, 8, 40⟩,
  ⟨457, 8, 8, 6, 40⟩,
  ⟨457, 9, 8, 8, 64⟩,
  ⟨457, 64, 8, 8, 40⟩,
  ⟨457, 65, 8, 8, 64⟩,
  ⟨457, 72, 8, 8, 64⟩,
  ⟨457, 73, 8, 8, 72⟩,
  ⟨457, 128, 8, 8, 40⟩,
  ⟨457, 129, 8, 8, 64⟩,
  ⟨457, 136, 8, 8, 64⟩,
  ⟨457, 137, 6, 8, 72⟩,
  ⟨457, 256, 8, 8, 40⟩,
  ⟨457, 264, 8, 8, 64⟩,
  ⟨457, 320, 8, 8, 64⟩,
  ⟨457, 328, 6, 8, 72⟩,
  ⟨458, 2, 8, 6, 38⟩,
  ⟨458, 8, 8, 6, 40⟩,
  ⟨458, 10, 8, 6, 64⟩,
  ⟨458, 64, 8, 8, 40⟩,
  ⟨458, 66, 8, 8, 64⟩,
  ⟨458, 72, 8, 8, 64⟩,
  ⟨458, 74, 8, 8, 72⟩,
  ⟨458, 128, 8, 8, 40⟩,
  ⟨458, 130, 8, 8, 64⟩,
  ⟨458, 136, 6, 8, 64⟩,
  ⟨458, 138, 6, 8, 72⟩,
  ⟨458, 256, 8, 8, 40⟩,
  ⟨458, 258, 8, 8, 64⟩,
  ⟨458, 264, 8, 8, 64⟩,
  ⟨458, 266, 8, 8, 72⟩,
  ⟨458, 320, 8, 8, 64⟩,
  ⟨458, 322, 8, 8, 72⟩,
  ⟨458, 328, 8, 8, 72⟩,
  ⟨458, 330, 8, 8, 64⟩,
  ⟨459, 1, 6, 8, 48⟩,
  ⟨459, 2, 8, 6, 46⟩,
  ⟨459, 8, 8, 4, 46⟩,
  ⟨459, 9, 6, 8, 74⟩,
  ⟨459, 10, 6, 6, 76⟩,
  ⟨459, 64, 8, 6, 48⟩,
  ⟨459, 65, 6, 8, 72⟩,
  ⟨459, 66, 6, 6, 76⟩,
  ⟨459, 72, 6, 6, 74⟩,
  ⟨459, 73, 6, 8, 86⟩,
  ⟨459, 74, 6, 8, 90⟩,
  ⟨459, 128, 6, 8, 48⟩,
  ⟨459, 129, 6, 8, 70⟩,
  ⟨459, 130, 6, 8, 74⟩,
  ⟨459, 136, 6, 8, 74⟩,
  ⟨459, 137, 6, 8, 84⟩,
  ⟨459, 138, 6, 8, 88⟩,
  ⟨459, 256, 6, 8, 48⟩,
  ⟨459, 258, 6, 8, 74⟩,
  ⟨459, 264, 6, 8, 74⟩,
  ⟨459, 266, 6, 8, 88⟩,
  ⟨459, 320, 6, 8, 72⟩,
  ⟨459, 322, 6, 8, 86⟩,
  ⟨459, 328, 6, 8, 86⟩,
  ⟨459, 330, 6, 8, 88⟩,
  ⟨460, 4, 8, 8, 40⟩,
  ⟨460, 8, 8, 8, 40⟩,
  ⟨460, 64, 8, 8, 40⟩,
  ⟨460, 68, 8, 8, 64⟩,
  ⟨460, 72, 8, 8, 64⟩,
  ⟨460, 128, 8, 8, 40⟩,
  ⟨460, 132, 6, 8, 64⟩,
  ⟨460, 136, 6, 8, 64⟩,
  ⟨460, 256, 8, 8, 40⟩,
  ⟨460, 260, 8, 8, 64⟩,
  ⟨460, 264, 8, 8, 64⟩,
  ⟨460, 320, 8, 8, 64⟩,
  ⟨460, 324, 6, 8, 72⟩,
  ⟨460, 328, 6, 8, 72⟩]

theorem erdos1011PriceS10A4L9Range457Keys : erdos1011PriceS10A4L9Range457Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range457Domain 457 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range457Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range457Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range457 {R J : Nat}
    (hR : 457 ≤ R ∧ R < 461) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range457Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range457Keys erdos1011PriceS10A4L9Range457Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range457
