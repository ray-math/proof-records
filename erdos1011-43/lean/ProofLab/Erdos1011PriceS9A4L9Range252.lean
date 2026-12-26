import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range252Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range252Table : List Erdos1011PriceWitness := [
  ⟨252, 4, 4, 4, 32⟩,
  ⟨252, 8, 4, 4, 32⟩,
  ⟨252, 16, 4, 4, 32⟩,
  ⟨252, 20, 4, 6, 50⟩,
  ⟨252, 32, 4, 4, 32⟩,
  ⟨252, 36, 4, 6, 50⟩,
  ⟨252, 40, 4, 6, 50⟩,
  ⟨252, 64, 4, 4, 32⟩,
  ⟨252, 68, 4, 6, 50⟩,
  ⟨252, 72, 4, 6, 50⟩,
  ⟨252, 80, 4, 6, 50⟩,
  ⟨252, 84, 4, 6, 64⟩,
  ⟨252, 128, 4, 4, 32⟩,
  ⟨252, 132, 4, 4, 50⟩,
  ⟨252, 136, 4, 6, 50⟩,
  ⟨252, 144, 4, 6, 50⟩,
  ⟨252, 148, 4, 6, 62⟩,
  ⟨252, 160, 4, 6, 50⟩,
  ⟨252, 164, 4, 6, 62⟩,
  ⟨252, 168, 4, 6, 64⟩,
  ⟨253, 1, 4, 0, 34⟩,
  ⟨253, 4, 4, 2, 36⟩,
  ⟨253, 5, 4, 2, 56⟩,
  ⟨253, 8, 4, 4, 36⟩,
  ⟨253, 9, 4, 4, 56⟩,
  ⟨253, 16, 4, 4, 36⟩,
  ⟨253, 17, 4, 4, 56⟩,
  ⟨253, 20, 4, 4, 58⟩,
  ⟨253, 21, 4, 4, 72⟩,
  ⟨253, 32, 4, 4, 36⟩,
  ⟨253, 33, 4, 4, 56⟩,
  ⟨253, 36, 4, 4, 58⟩,
  ⟨253, 37, 4, 4, 72⟩,
  ⟨253, 40, 3, 6, 58⟩,
  ⟨253, 41, 3, 6, 70⟩,
  ⟨253, 64, 4, 4, 36⟩,
  ⟨253, 65, 4, 4, 56⟩,
  ⟨253, 68, 4, 4, 58⟩,
  ⟨253, 69, 3, 5, 72⟩,
  ⟨253, 72, 3, 6, 56⟩,
  ⟨253, 73, 3, 6, 68⟩,
  ⟨253, 80, 3, 6, 58⟩,
  ⟨253, 81, 3, 6, 70⟩,
  ⟨253, 84, 3, 6, 71⟩,
  ⟨253, 85, 3, 6, 79⟩,
  ⟨253, 128, 4, 2, 36⟩,
  ⟨253, 129, 4, 2, 56⟩,
  ⟨253, 132, 4, 4, 56⟩,
  ⟨253, 133, 4, 4, 70⟩,
  ⟨253, 136, 4, 4, 58⟩,
  ⟨253, 137, 3, 5, 72⟩,
  ⟨253, 144, 4, 4, 58⟩,
  ⟨253, 145, 4, 4, 72⟩,
  ⟨253, 148, 4, 6, 72⟩,
  ⟨253, 149, 4, 6, 80⟩,
  ⟨253, 160, 4, 4, 58⟩,
  ⟨253, 161, 4, 4, 72⟩,
  ⟨253, 164, 4, 6, 72⟩,
  ⟨253, 165, 4, 6, 80⟩,
  ⟨253, 168, 3, 6, 71⟩,
  ⟨253, 169, 3, 6, 79⟩]

theorem erdos1011PriceS9A4L9Range252Keys : erdos1011PriceS9A4L9Range252Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range252Domain 252 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range252Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range252Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range252 {R J : Nat}
    (hR : 252 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range252Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range252Keys erdos1011PriceS9A4L9Range252Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range252
