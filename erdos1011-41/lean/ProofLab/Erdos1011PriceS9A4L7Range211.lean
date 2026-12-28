import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range211Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range211Table : List Erdos1011PriceWitness := [
  ⟨211, 1, 6, 8, 38⟩,
  ⟨211, 2, 6, 6, 40⟩,
  ⟨211, 16, 8, 4, 38⟩,
  ⟨211, 17, 6, 8, 58⟩,
  ⟨211, 18, 6, 6, 58⟩,
  ⟨211, 64, 8, 6, 38⟩,
  ⟨211, 66, 6, 6, 60⟩,
  ⟨211, 80, 6, 6, 60⟩,
  ⟨211, 82, 6, 8, 68⟩,
  ⟨211, 128, 6, 8, 38⟩,
  ⟨211, 129, 6, 8, 54⟩,
  ⟨211, 130, 6, 8, 56⟩,
  ⟨211, 144, 6, 8, 58⟩,
  ⟨211, 145, 4, 8, 62⟩,
  ⟨211, 146, 6, 8, 64⟩,
  ⟨211, 192, 6, 8, 58⟩,
  ⟨211, 194, 6, 8, 64⟩,
  ⟨211, 208, 6, 8, 66⟩,
  ⟨211, 210, 6, 8, 60⟩,
  ⟨212, 4, 8, 6, 32⟩,
  ⟨212, 16, 8, 6, 30⟩,
  ⟨212, 20, 8, 6, 48⟩,
  ⟨212, 64, 8, 6, 32⟩,
  ⟨212, 68, 8, 6, 48⟩,
  ⟨212, 80, 8, 6, 48⟩,
  ⟨212, 84, 8, 8, 48⟩,
  ⟨212, 128, 6, 8, 30⟩,
  ⟨212, 132, 6, 8, 42⟩,
  ⟨212, 144, 6, 8, 44⟩,
  ⟨212, 148, 6, 8, 44⟩,
  ⟨212, 192, 6, 8, 42⟩,
  ⟨212, 196, 4, 8, 40⟩,
  ⟨212, 208, 6, 8, 44⟩,
  ⟨212, 212, 0, 8, 32⟩,
  ⟨213, 1, 8, 6, 40⟩,
  ⟨213, 4, 8, 4, 38⟩,
  ⟨213, 5, 6, 6, 62⟩,
  ⟨213, 16, 8, 4, 38⟩,
  ⟨213, 17, 6, 6, 60⟩,
  ⟨213, 20, 6, 6, 60⟩,
  ⟨213, 21, 6, 6, 70⟩,
  ⟨213, 64, 8, 6, 40⟩,
  ⟨213, 68, 6, 6, 60⟩,
  ⟨213, 80, 6, 6, 62⟩,
  ⟨213, 84, 6, 6, 70⟩,
  ⟨213, 128, 6, 8, 36⟩,
  ⟨213, 129, 4, 8, 54⟩,
  ⟨213, 132, 6, 8, 56⟩,
  ⟨213, 133, 4, 8, 60⟩,
  ⟨213, 144, 6, 8, 56⟩,
  ⟨213, 145, 4, 8, 60⟩,
  ⟨213, 148, 6, 8, 64⟩,
  ⟨213, 149, 4, 8, 58⟩,
  ⟨213, 192, 4, 8, 54⟩,
  ⟨213, 196, 4, 8, 60⟩,
  ⟨213, 208, 4, 8, 60⟩,
  ⟨213, 212, 4, 8, 58⟩,
  ⟨214, 2, 8, 6, 40⟩,
  ⟨214, 4, 8, 6, 40⟩,
  ⟨214, 16, 8, 4, 38⟩,
  ⟨214, 18, 6, 6, 60⟩,
  ⟨214, 20, 6, 6, 62⟩,
  ⟨214, 64, 8, 4, 38⟩,
  ⟨214, 66, 6, 6, 62⟩,
  ⟨214, 68, 6, 6, 60⟩,
  ⟨214, 80, 6, 6, 60⟩,
  ⟨214, 82, 6, 6, 70⟩,
  ⟨214, 84, 6, 6, 70⟩,
  ⟨214, 128, 6, 8, 36⟩,
  ⟨214, 130, 4, 8, 54⟩,
  ⟨214, 132, 4, 8, 54⟩,
  ⟨214, 144, 6, 8, 56⟩,
  ⟨214, 146, 4, 8, 60⟩,
  ⟨214, 148, 4, 8, 60⟩,
  ⟨214, 192, 6, 8, 56⟩,
  ⟨214, 194, 4, 8, 60⟩,
  ⟨214, 196, 4, 8, 60⟩,
  ⟨214, 208, 6, 8, 64⟩,
  ⟨214, 210, 4, 8, 58⟩,
  ⟨214, 212, 4, 8, 58⟩]

theorem erdos1011PriceS9A4L7Range211Keys : erdos1011PriceS9A4L7Range211Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range211Domain 211 4 := by decide +kernel

theorem erdos1011PriceS9A4L7Range211Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range211Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range211 {R J : Nat}
    (hR : 211 ≤ R ∧ R < 215) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range211Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range211Keys erdos1011PriceS9A4L7Range211Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range211
