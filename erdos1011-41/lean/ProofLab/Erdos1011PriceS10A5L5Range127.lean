import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range127Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range127Table : List Erdos1011PriceWitness := [
  ⟨127, 1, 6, 6, 56⟩,
  ⟨127, 2, 6, 6, 56⟩,
  ⟨127, 4, 6, 6, 56⟩,
  ⟨127, 5, 6, 8, 88⟩,
  ⟨127, 8, 6, 6, 56⟩,
  ⟨127, 9, 6, 8, 88⟩,
  ⟨127, 10, 6, 8, 88⟩,
  ⟨127, 16, 6, 6, 56⟩,
  ⟨127, 18, 6, 8, 88⟩,
  ⟨127, 20, 6, 8, 88⟩,
  ⟨127, 32, 6, 6, 56⟩,
  ⟨127, 33, 6, 8, 88⟩,
  ⟨127, 34, 6, 8, 88⟩,
  ⟨127, 36, 6, 8, 88⟩,
  ⟨127, 37, 6, 10, 110⟩,
  ⟨127, 40, 6, 8, 88⟩,
  ⟨127, 41, 6, 10, 110⟩,
  ⟨127, 42, 6, 10, 110⟩,
  ⟨127, 48, 6, 8, 88⟩,
  ⟨127, 50, 6, 10, 110⟩,
  ⟨127, 52, 6, 10, 110⟩,
  ⟨127, 64, 6, 6, 56⟩,
  ⟨127, 65, 6, 8, 88⟩,
  ⟨127, 66, 6, 8, 88⟩,
  ⟨127, 68, 6, 8, 88⟩,
  ⟨127, 69, 6, 10, 110⟩,
  ⟨127, 72, 6, 8, 88⟩,
  ⟨127, 73, 6, 10, 110⟩,
  ⟨127, 74, 6, 10, 110⟩,
  ⟨127, 80, 6, 8, 88⟩,
  ⟨127, 82, 6, 10, 110⟩,
  ⟨127, 84, 6, 10, 110⟩,
  ⟨127, 96, 6, 8, 88⟩,
  ⟨127, 97, 6, 10, 110⟩,
  ⟨127, 98, 6, 10, 110⟩,
  ⟨127, 100, 6, 10, 110⟩,
  ⟨127, 101, 5, 10, 118⟩,
  ⟨127, 104, 6, 10, 110⟩,
  ⟨127, 105, 5, 10, 118⟩,
  ⟨127, 106, 5, 10, 118⟩,
  ⟨127, 112, 6, 10, 110⟩,
  ⟨127, 114, 5, 10, 118⟩,
  ⟨127, 116, 5, 10, 118⟩,
  ⟨128, 128, 0, 10, 10⟩,
  ⟨129, 1, 10, 10, 20⟩,
  ⟨129, 128, 10, 10, 20⟩,
  ⟨129, 129, 0, 10, 20⟩,
  ⟨130, 2, 10, 10, 20⟩,
  ⟨130, 128, 10, 10, 20⟩,
  ⟨130, 130, 0, 10, 20⟩,
  ⟨131, 1, 10, 10, 30⟩,
  ⟨131, 2, 10, 10, 30⟩,
  ⟨131, 128, 10, 10, 30⟩,
  ⟨131, 129, 10, 10, 40⟩,
  ⟨131, 130, 10, 10, 40⟩,
  ⟨132, 4, 10, 10, 20⟩,
  ⟨132, 128, 10, 10, 20⟩,
  ⟨132, 132, 0, 10, 20⟩,
  ⟨133, 1, 10, 10, 30⟩,
  ⟨133, 4, 10, 10, 30⟩,
  ⟨133, 5, 10, 10, 40⟩,
  ⟨133, 128, 10, 10, 30⟩,
  ⟨133, 129, 10, 10, 40⟩,
  ⟨133, 132, 10, 10, 40⟩,
  ⟨133, 133, 0, 10, 30⟩,
  ⟨134, 2, 10, 10, 30⟩,
  ⟨134, 4, 10, 10, 30⟩,
  ⟨134, 128, 10, 10, 30⟩,
  ⟨134, 130, 10, 10, 40⟩,
  ⟨134, 132, 10, 10, 40⟩,
  ⟨135, 1, 10, 10, 40⟩,
  ⟨135, 2, 10, 10, 40⟩,
  ⟨135, 4, 10, 10, 40⟩,
  ⟨135, 5, 10, 10, 60⟩,
  ⟨135, 128, 10, 10, 40⟩,
  ⟨135, 129, 10, 10, 60⟩,
  ⟨135, 130, 10, 10, 60⟩,
  ⟨135, 132, 10, 10, 60⟩,
  ⟨135, 133, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L5Range127Keys : erdos1011PriceS10A5L5Range127Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range127Domain 127 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range127Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range127Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range127 {R J : Nat}
    (hR : 127 ≤ R ∧ R < 136) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range127Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range127Keys erdos1011PriceS10A5L5Range127Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range127
