import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range457Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range457Table : List Erdos1011PriceWitness := [
  ⟨457, 1, 6, 6, 30⟩,
  ⟨457, 8, 6, 4, 30⟩,
  ⟨457, 9, 6, 6, 48⟩,
  ⟨457, 64, 6, 6, 30⟩,
  ⟨457, 65, 6, 6, 50⟩,
  ⟨457, 72, 6, 6, 48⟩,
  ⟨457, 73, 6, 6, 56⟩,
  ⟨457, 128, 6, 6, 30⟩,
  ⟨457, 129, 6, 6, 52⟩,
  ⟨457, 136, 6, 6, 50⟩,
  ⟨457, 137, 4, 8, 60⟩,
  ⟨457, 256, 6, 6, 30⟩,
  ⟨457, 264, 6, 6, 50⟩,
  ⟨457, 320, 6, 6, 52⟩,
  ⟨457, 328, 4, 8, 60⟩,
  ⟨458, 2, 6, 4, 34⟩,
  ⟨458, 8, 6, 4, 36⟩,
  ⟨458, 10, 6, 4, 54⟩,
  ⟨458, 64, 6, 6, 36⟩,
  ⟨458, 66, 6, 6, 54⟩,
  ⟨458, 72, 6, 6, 54⟩,
  ⟨458, 74, 6, 6, 60⟩,
  ⟨458, 128, 6, 8, 34⟩,
  ⟨458, 130, 6, 6, 54⟩,
  ⟨458, 136, 4, 8, 54⟩,
  ⟨458, 138, 4, 8, 62⟩,
  ⟨458, 256, 6, 6, 36⟩,
  ⟨458, 258, 6, 6, 54⟩,
  ⟨458, 264, 6, 6, 54⟩,
  ⟨458, 266, 6, 6, 62⟩,
  ⟨458, 320, 6, 6, 56⟩,
  ⟨458, 322, 6, 6, 64⟩,
  ⟨458, 328, 6, 6, 62⟩,
  ⟨458, 330, 6, 8, 60⟩,
  ⟨459, 1, 4, 6, 36⟩,
  ⟨459, 2, 6, 4, 34⟩,
  ⟨459, 8, 6, 2, 34⟩,
  ⟨459, 9, 4, 6, 54⟩,
  ⟨459, 10, 4, 4, 56⟩,
  ⟨459, 64, 6, 4, 36⟩,
  ⟨459, 65, 4, 6, 54⟩,
  ⟨459, 66, 4, 4, 56⟩,
  ⟨459, 72, 4, 4, 54⟩,
  ⟨459, 73, 4, 6, 64⟩,
  ⟨459, 74, 4, 6, 66⟩,
  ⟨459, 128, 4, 6, 36⟩,
  ⟨459, 129, 4, 6, 54⟩,
  ⟨459, 130, 4, 6, 54⟩,
  ⟨459, 136, 4, 6, 54⟩,
  ⟨459, 137, 4, 6, 66⟩,
  ⟨459, 138, 4, 6, 66⟩,
  ⟨459, 256, 4, 6, 36⟩,
  ⟨459, 258, 4, 6, 54⟩,
  ⟨459, 264, 4, 6, 54⟩,
  ⟨459, 266, 4, 6, 66⟩,
  ⟨459, 320, 4, 6, 54⟩,
  ⟨459, 322, 4, 6, 66⟩,
  ⟨459, 328, 4, 6, 64⟩,
  ⟨459, 330, 4, 6, 72⟩,
  ⟨460, 4, 6, 6, 30⟩,
  ⟨460, 8, 6, 6, 30⟩,
  ⟨460, 64, 6, 6, 30⟩,
  ⟨460, 68, 6, 6, 50⟩,
  ⟨460, 72, 6, 6, 48⟩,
  ⟨460, 128, 6, 6, 30⟩,
  ⟨460, 132, 4, 6, 52⟩,
  ⟨460, 136, 4, 6, 52⟩,
  ⟨460, 256, 6, 6, 30⟩,
  ⟨460, 260, 6, 6, 48⟩,
  ⟨460, 264, 6, 6, 50⟩,
  ⟨460, 320, 6, 6, 50⟩,
  ⟨460, 324, 4, 6, 60⟩,
  ⟨460, 328, 4, 6, 60⟩]

theorem erdos1011PriceS9A4L9Range457Keys : erdos1011PriceS9A4L9Range457Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range457Domain 457 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range457Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range457Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range457 {R J : Nat}
    (hR : 457 ≤ R ∧ R < 461) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range457Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range457Keys erdos1011PriceS9A4L9Range457Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range457
