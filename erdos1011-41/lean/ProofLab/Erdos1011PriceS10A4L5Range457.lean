import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range457Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range457Table : List Erdos1011PriceWitness := [
  ⟨457, 1, 8, 6, 40⟩,
  ⟨457, 8, 8, 6, 40⟩,
  ⟨457, 9, 8, 8, 64⟩,
  ⟨457, 64, 8, 8, 40⟩,
  ⟨457, 65, 8, 8, 64⟩,
  ⟨457, 72, 8, 8, 64⟩,
  ⟨457, 73, 8, 8, 72⟩,
  ⟨457, 128, 8, 8, 40⟩,
  ⟨457, 129, 8, 8, 64⟩,
  ⟨457, 136, 8, 8, 64⟩,
  ⟨457, 137, 8, 8, 72⟩,
  ⟨457, 192, 8, 8, 64⟩,
  ⟨457, 193, 8, 8, 72⟩,
  ⟨457, 200, 8, 8, 72⟩,
  ⟨457, 201, 8, 8, 64⟩,
  ⟨457, 256, 8, 8, 40⟩,
  ⟨457, 257, 8, 8, 64⟩,
  ⟨457, 264, 8, 8, 64⟩,
  ⟨457, 265, 8, 8, 72⟩,
  ⟨457, 320, 8, 8, 64⟩,
  ⟨457, 321, 8, 8, 72⟩,
  ⟨457, 328, 8, 8, 72⟩,
  ⟨457, 329, 8, 8, 64⟩,
  ⟨457, 384, 8, 8, 64⟩,
  ⟨457, 385, 8, 8, 72⟩,
  ⟨457, 392, 8, 8, 72⟩,
  ⟨457, 393, 8, 8, 64⟩,
  ⟨457, 448, 6, 8, 64⟩,
  ⟨457, 449, 4, 8, 58⟩,
  ⟨457, 456, 4, 8, 58⟩,
  ⟨458, 2, 8, 6, 40⟩,
  ⟨458, 8, 8, 6, 40⟩,
  ⟨458, 10, 8, 8, 64⟩,
  ⟨458, 64, 8, 8, 40⟩,
  ⟨458, 66, 8, 8, 64⟩,
  ⟨458, 72, 8, 8, 64⟩,
  ⟨458, 74, 8, 8, 72⟩,
  ⟨458, 128, 8, 8, 40⟩,
  ⟨458, 130, 8, 8, 64⟩,
  ⟨458, 136, 8, 8, 64⟩,
  ⟨458, 138, 8, 8, 72⟩,
  ⟨458, 192, 8, 8, 64⟩,
  ⟨458, 194, 8, 8, 72⟩,
  ⟨458, 200, 8, 8, 72⟩,
  ⟨458, 202, 8, 8, 64⟩,
  ⟨458, 256, 8, 8, 40⟩,
  ⟨458, 258, 8, 8, 64⟩,
  ⟨458, 264, 8, 8, 64⟩,
  ⟨458, 266, 8, 8, 72⟩,
  ⟨458, 320, 8, 8, 64⟩,
  ⟨458, 322, 8, 8, 72⟩,
  ⟨458, 328, 8, 8, 72⟩,
  ⟨458, 330, 8, 8, 64⟩,
  ⟨458, 384, 8, 8, 64⟩,
  ⟨458, 386, 8, 8, 72⟩,
  ⟨458, 392, 8, 8, 72⟩,
  ⟨458, 394, 8, 8, 64⟩,
  ⟨458, 448, 6, 8, 64⟩,
  ⟨458, 450, 4, 8, 58⟩,
  ⟨458, 456, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range457Keys : erdos1011PriceS10A4L5Range457Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range457Domain 457 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range457Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range457Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range457 {R J : Nat}
    (hR : 457 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range457Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range457Keys erdos1011PriceS10A4L5Range457Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range457
