import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range127Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range127Table : List Erdos1011PriceWitness := [
  ⟨127, 1, 4, 4, 42⟩,
  ⟨127, 2, 4, 4, 42⟩,
  ⟨127, 4, 4, 4, 42⟩,
  ⟨127, 5, 4, 6, 64⟩,
  ⟨127, 8, 4, 4, 42⟩,
  ⟨127, 9, 4, 6, 64⟩,
  ⟨127, 10, 4, 6, 64⟩,
  ⟨127, 16, 4, 4, 42⟩,
  ⟨127, 18, 4, 6, 64⟩,
  ⟨127, 20, 4, 6, 64⟩,
  ⟨127, 32, 4, 4, 42⟩,
  ⟨127, 33, 4, 6, 64⟩,
  ⟨127, 34, 4, 6, 64⟩,
  ⟨127, 36, 4, 6, 64⟩,
  ⟨127, 37, 4, 8, 82⟩,
  ⟨127, 40, 4, 6, 64⟩,
  ⟨127, 41, 4, 8, 82⟩,
  ⟨127, 42, 4, 8, 82⟩,
  ⟨127, 48, 4, 6, 64⟩,
  ⟨127, 50, 4, 8, 82⟩,
  ⟨127, 52, 4, 8, 82⟩,
  ⟨127, 64, 4, 4, 42⟩,
  ⟨127, 65, 4, 6, 64⟩,
  ⟨127, 66, 4, 6, 64⟩,
  ⟨127, 68, 4, 6, 64⟩,
  ⟨127, 69, 4, 8, 82⟩,
  ⟨127, 72, 4, 6, 64⟩,
  ⟨127, 73, 4, 8, 82⟩,
  ⟨127, 74, 4, 8, 82⟩,
  ⟨127, 80, 4, 6, 64⟩,
  ⟨127, 82, 4, 8, 82⟩,
  ⟨127, 84, 4, 8, 82⟩,
  ⟨127, 96, 4, 6, 64⟩,
  ⟨127, 97, 4, 8, 82⟩,
  ⟨127, 98, 4, 8, 82⟩,
  ⟨127, 100, 4, 8, 82⟩,
  ⟨127, 101, 4, 10, 94⟩,
  ⟨127, 104, 4, 8, 82⟩,
  ⟨127, 105, 4, 10, 94⟩,
  ⟨127, 106, 4, 10, 94⟩,
  ⟨127, 112, 4, 8, 82⟩,
  ⟨127, 114, 4, 10, 94⟩,
  ⟨127, 116, 4, 10, 94⟩,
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
  ⟨131, 129, 8, 10, 40⟩,
  ⟨131, 130, 8, 10, 40⟩,
  ⟨132, 4, 10, 10, 20⟩,
  ⟨132, 128, 10, 10, 20⟩,
  ⟨132, 132, 0, 10, 20⟩,
  ⟨133, 1, 10, 8, 30⟩,
  ⟨133, 4, 10, 8, 30⟩,
  ⟨133, 5, 10, 10, 40⟩,
  ⟨133, 128, 8, 10, 30⟩,
  ⟨133, 129, 8, 10, 38⟩,
  ⟨133, 132, 8, 10, 38⟩,
  ⟨133, 133, 0, 10, 30⟩,
  ⟨134, 2, 10, 10, 30⟩,
  ⟨134, 4, 10, 10, 30⟩,
  ⟨134, 128, 10, 10, 30⟩,
  ⟨134, 130, 8, 10, 40⟩,
  ⟨134, 132, 8, 10, 40⟩,
  ⟨135, 1, 10, 8, 40⟩,
  ⟨135, 2, 10, 10, 40⟩,
  ⟨135, 4, 10, 8, 40⟩,
  ⟨135, 5, 8, 10, 60⟩,
  ⟨135, 128, 10, 10, 40⟩,
  ⟨135, 129, 8, 10, 58⟩,
  ⟨135, 130, 8, 10, 56⟩,
  ⟨135, 132, 8, 10, 58⟩,
  ⟨135, 133, 8, 10, 58⟩]

theorem erdos1011PriceS9A5L5Range127Keys : erdos1011PriceS9A5L5Range127Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range127Domain 127 9 := by decide +kernel

theorem erdos1011PriceS9A5L5Range127Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range127Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range127 {R J : Nat}
    (hR : 127 ≤ R ∧ R < 136) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range127Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range127Keys erdos1011PriceS9A5L5Range127Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range127
