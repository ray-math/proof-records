import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range127Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range127Table : List Erdos1011PriceWitness := [
  ⟨127, 1, 3, 3, 28⟩,
  ⟨127, 2, 3, 3, 28⟩,
  ⟨127, 4, 3, 3, 28⟩,
  ⟨127, 5, 3, 5, 46⟩,
  ⟨127, 8, 3, 3, 28⟩,
  ⟨127, 9, 3, 5, 46⟩,
  ⟨127, 10, 3, 5, 46⟩,
  ⟨127, 16, 3, 3, 28⟩,
  ⟨127, 18, 3, 5, 46⟩,
  ⟨127, 20, 3, 5, 46⟩,
  ⟨127, 32, 3, 3, 28⟩,
  ⟨127, 33, 3, 5, 46⟩,
  ⟨127, 34, 3, 5, 46⟩,
  ⟨127, 36, 3, 5, 46⟩,
  ⟨127, 37, 3, 6, 61⟩,
  ⟨127, 40, 3, 5, 46⟩,
  ⟨127, 41, 3, 6, 61⟩,
  ⟨127, 42, 3, 6, 61⟩,
  ⟨127, 48, 3, 5, 46⟩,
  ⟨127, 50, 3, 6, 61⟩,
  ⟨127, 52, 3, 6, 61⟩,
  ⟨127, 64, 3, 3, 28⟩,
  ⟨127, 65, 3, 5, 46⟩,
  ⟨127, 66, 3, 5, 46⟩,
  ⟨127, 68, 3, 5, 46⟩,
  ⟨127, 69, 3, 6, 61⟩,
  ⟨127, 72, 3, 5, 46⟩,
  ⟨127, 73, 3, 6, 61⟩,
  ⟨127, 74, 3, 6, 61⟩,
  ⟨127, 80, 3, 5, 46⟩,
  ⟨127, 82, 3, 6, 61⟩,
  ⟨127, 84, 3, 6, 61⟩,
  ⟨127, 96, 3, 5, 46⟩,
  ⟨127, 97, 2, 6, 62⟩,
  ⟨127, 98, 2, 6, 62⟩,
  ⟨127, 100, 2, 6, 62⟩,
  ⟨127, 101, 2, 8, 68⟩,
  ⟨127, 104, 2, 6, 62⟩,
  ⟨127, 105, 2, 8, 68⟩,
  ⟨127, 106, 2, 8, 68⟩,
  ⟨127, 112, 2, 6, 62⟩,
  ⟨127, 114, 2, 8, 68⟩,
  ⟨127, 116, 2, 8, 68⟩,
  ⟨128, 128, 0, 10, 10⟩,
  ⟨129, 1, 10, 8, 18⟩,
  ⟨129, 128, 8, 10, 18⟩,
  ⟨129, 129, 0, 10, 20⟩,
  ⟨130, 2, 10, 8, 18⟩,
  ⟨130, 128, 8, 10, 18⟩,
  ⟨130, 130, 0, 10, 20⟩,
  ⟨131, 1, 8, 8, 26⟩,
  ⟨131, 2, 8, 8, 26⟩,
  ⟨131, 128, 8, 8, 26⟩,
  ⟨131, 129, 6, 10, 36⟩,
  ⟨131, 130, 6, 10, 36⟩,
  ⟨132, 4, 10, 8, 18⟩,
  ⟨132, 128, 8, 10, 18⟩,
  ⟨132, 132, 0, 10, 20⟩,
  ⟨133, 1, 8, 6, 28⟩,
  ⟨133, 4, 8, 6, 28⟩,
  ⟨133, 5, 8, 8, 36⟩,
  ⟨133, 128, 6, 10, 26⟩,
  ⟨133, 129, 6, 10, 34⟩,
  ⟨133, 132, 6, 10, 34⟩,
  ⟨133, 133, 0, 10, 30⟩,
  ⟨134, 2, 8, 8, 26⟩,
  ⟨134, 4, 8, 8, 26⟩,
  ⟨134, 128, 8, 8, 26⟩,
  ⟨134, 130, 6, 10, 36⟩,
  ⟨134, 132, 6, 10, 36⟩,
  ⟨135, 1, 8, 6, 32⟩,
  ⟨135, 2, 8, 8, 32⟩,
  ⟨135, 4, 8, 6, 32⟩,
  ⟨135, 5, 6, 8, 48⟩,
  ⟨135, 128, 8, 8, 32⟩,
  ⟨135, 129, 6, 8, 48⟩,
  ⟨135, 130, 6, 8, 48⟩,
  ⟨135, 132, 6, 8, 48⟩,
  ⟨135, 133, 6, 8, 52⟩]

theorem erdos1011PriceS8L5Range127Keys : erdos1011PriceS8L5Range127Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range127Domain 127 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range127Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range127Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range127 {R J : Nat}
    (hR : 127 ≤ R ∧ R < 136) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range127Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range127Keys erdos1011PriceS8L5Range127Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range127
