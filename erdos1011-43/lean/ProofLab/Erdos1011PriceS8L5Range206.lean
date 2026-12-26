import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range206Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 6, 4, 30⟩,
  ⟨206, 4, 6, 6, 30⟩,
  ⟨206, 8, 6, 4, 30⟩,
  ⟨206, 10, 4, 6, 48⟩,
  ⟨206, 64, 6, 6, 30⟩,
  ⟨206, 66, 4, 6, 48⟩,
  ⟨206, 68, 4, 6, 48⟩,
  ⟨206, 72, 4, 6, 48⟩,
  ⟨206, 74, 4, 6, 56⟩,
  ⟨206, 128, 6, 6, 30⟩,
  ⟨206, 130, 4, 6, 48⟩,
  ⟨206, 132, 4, 6, 48⟩,
  ⟨206, 136, 4, 6, 48⟩,
  ⟨206, 138, 4, 6, 56⟩,
  ⟨206, 192, 4, 6, 48⟩,
  ⟨206, 194, 4, 8, 56⟩,
  ⟨206, 196, 3, 8, 56⟩,
  ⟨206, 200, 4, 8, 56⟩,
  ⟨206, 202, 4, 8, 58⟩,
  ⟨207, 1, 4, 2, 32⟩,
  ⟨207, 2, 4, 4, 32⟩,
  ⟨207, 4, 4, 4, 32⟩,
  ⟨207, 5, 4, 4, 50⟩,
  ⟨207, 8, 4, 2, 32⟩,
  ⟨207, 9, 4, 4, 50⟩,
  ⟨207, 10, 4, 4, 50⟩,
  ⟨207, 64, 4, 4, 32⟩,
  ⟨207, 65, 4, 4, 50⟩,
  ⟨207, 66, 4, 6, 50⟩,
  ⟨207, 68, 4, 6, 50⟩,
  ⟨207, 69, 4, 6, 62⟩,
  ⟨207, 72, 4, 4, 50⟩,
  ⟨207, 73, 4, 6, 62⟩,
  ⟨207, 74, 4, 6, 62⟩,
  ⟨207, 128, 4, 4, 32⟩,
  ⟨207, 129, 4, 4, 50⟩,
  ⟨207, 130, 4, 6, 50⟩,
  ⟨207, 132, 4, 6, 50⟩,
  ⟨207, 133, 4, 6, 62⟩,
  ⟨207, 136, 4, 4, 50⟩,
  ⟨207, 137, 4, 6, 62⟩,
  ⟨207, 138, 4, 6, 62⟩,
  ⟨207, 192, 4, 6, 50⟩,
  ⟨207, 193, 3, 7, 61⟩,
  ⟨207, 194, 2, 8, 60⟩,
  ⟨207, 196, 2, 8, 60⟩,
  ⟨207, 197, 2, 8, 64⟩,
  ⟨207, 200, 3, 7, 61⟩,
  ⟨207, 201, 2, 8, 66⟩,
  ⟨207, 202, 2, 8, 64⟩,
  ⟨208, 16, 8, 6, 22⟩,
  ⟨208, 64, 8, 8, 24⟩,
  ⟨208, 80, 8, 8, 32⟩,
  ⟨208, 128, 8, 8, 24⟩,
  ⟨208, 144, 8, 8, 32⟩,
  ⟨208, 192, 4, 10, 32⟩,
  ⟨208, 208, 0, 10, 30⟩,
  ⟨209, 1, 6, 6, 28⟩,
  ⟨209, 16, 6, 6, 28⟩,
  ⟨209, 64, 6, 6, 28⟩,
  ⟨209, 65, 6, 8, 42⟩,
  ⟨209, 80, 6, 8, 42⟩,
  ⟨209, 128, 6, 6, 28⟩,
  ⟨209, 129, 6, 8, 42⟩,
  ⟨209, 144, 6, 8, 42⟩,
  ⟨209, 192, 4, 8, 42⟩,
  ⟨209, 193, 4, 8, 46⟩,
  ⟨209, 208, 4, 8, 46⟩]

theorem erdos1011PriceS8L5Range206Keys : erdos1011PriceS8L5Range206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range206Domain 206 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range206Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 210) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range206Keys erdos1011PriceS8L5Range206Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range206
