import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range905Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range905Table : List Erdos1011PriceWitness := [
  ⟨905, 1, 8, 6, 40⟩,
  ⟨905, 8, 8, 6, 40⟩,
  ⟨905, 9, 8, 8, 64⟩,
  ⟨905, 128, 8, 8, 40⟩,
  ⟨905, 129, 8, 8, 64⟩,
  ⟨905, 136, 8, 8, 64⟩,
  ⟨905, 137, 8, 8, 72⟩,
  ⟨905, 256, 8, 8, 40⟩,
  ⟨905, 257, 8, 8, 64⟩,
  ⟨905, 264, 8, 8, 64⟩,
  ⟨905, 265, 8, 8, 72⟩,
  ⟨905, 384, 8, 8, 64⟩,
  ⟨905, 385, 8, 8, 72⟩,
  ⟨905, 392, 8, 8, 72⟩,
  ⟨905, 393, 8, 8, 64⟩,
  ⟨905, 512, 8, 8, 40⟩,
  ⟨905, 513, 8, 8, 64⟩,
  ⟨905, 520, 8, 8, 64⟩,
  ⟨905, 521, 8, 8, 72⟩,
  ⟨905, 640, 8, 8, 64⟩,
  ⟨905, 641, 8, 8, 72⟩,
  ⟨905, 648, 8, 8, 72⟩,
  ⟨905, 649, 8, 8, 64⟩,
  ⟨905, 768, 8, 8, 64⟩,
  ⟨905, 769, 8, 8, 72⟩,
  ⟨905, 776, 8, 8, 72⟩,
  ⟨905, 777, 8, 8, 64⟩,
  ⟨905, 896, 6, 8, 64⟩,
  ⟨905, 897, 4, 8, 58⟩,
  ⟨905, 904, 4, 8, 58⟩,
  ⟨906, 2, 8, 6, 40⟩,
  ⟨906, 8, 8, 6, 40⟩,
  ⟨906, 10, 8, 8, 64⟩,
  ⟨906, 128, 8, 8, 40⟩,
  ⟨906, 130, 8, 8, 64⟩,
  ⟨906, 136, 8, 8, 64⟩,
  ⟨906, 138, 8, 8, 72⟩,
  ⟨906, 256, 8, 8, 40⟩,
  ⟨906, 258, 8, 8, 64⟩,
  ⟨906, 264, 8, 8, 64⟩,
  ⟨906, 266, 8, 8, 72⟩,
  ⟨906, 384, 8, 8, 64⟩,
  ⟨906, 386, 8, 8, 72⟩,
  ⟨906, 392, 8, 8, 72⟩,
  ⟨906, 394, 8, 8, 64⟩,
  ⟨906, 512, 8, 8, 40⟩,
  ⟨906, 514, 8, 8, 64⟩,
  ⟨906, 520, 8, 8, 64⟩,
  ⟨906, 522, 8, 8, 72⟩,
  ⟨906, 640, 8, 8, 64⟩,
  ⟨906, 642, 8, 8, 72⟩,
  ⟨906, 648, 8, 8, 72⟩,
  ⟨906, 650, 8, 8, 64⟩,
  ⟨906, 768, 8, 8, 64⟩,
  ⟨906, 770, 8, 8, 72⟩,
  ⟨906, 776, 8, 8, 72⟩,
  ⟨906, 778, 8, 8, 64⟩,
  ⟨906, 896, 6, 8, 64⟩,
  ⟨906, 898, 4, 8, 58⟩,
  ⟨906, 904, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range905Keys : erdos1011PriceS10A4L5Range905Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range905Domain 905 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range905Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range905Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range905 {R J : Nat}
    (hR : 905 ≤ R ∧ R < 907) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range905Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range905Keys erdos1011PriceS10A4L5Range905Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range905
