import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range235Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range235Table : List Erdos1011PriceWitness := [
  ⟨235, 1, 6, 4, 38⟩,
  ⟨235, 2, 6, 4, 38⟩,
  ⟨235, 8, 6, 2, 36⟩,
  ⟨235, 9, 4, 4, 58⟩,
  ⟨235, 10, 4, 4, 60⟩,
  ⟨235, 32, 6, 4, 38⟩,
  ⟨235, 33, 4, 6, 58⟩,
  ⟨235, 34, 4, 6, 58⟩,
  ⟨235, 40, 4, 4, 60⟩,
  ⟨235, 41, 4, 6, 68⟩,
  ⟨235, 42, 4, 6, 70⟩,
  ⟨235, 64, 4, 6, 36⟩,
  ⟨235, 65, 4, 6, 54⟩,
  ⟨235, 66, 4, 6, 54⟩,
  ⟨235, 72, 4, 6, 54⟩,
  ⟨235, 73, 3, 6, 64⟩,
  ⟨235, 74, 4, 6, 66⟩,
  ⟨235, 128, 6, 4, 38⟩,
  ⟨235, 129, 4, 6, 60⟩,
  ⟨235, 130, 4, 6, 58⟩,
  ⟨235, 136, 4, 4, 58⟩,
  ⟨235, 137, 4, 6, 70⟩,
  ⟨235, 138, 4, 6, 68⟩,
  ⟨235, 160, 4, 6, 58⟩,
  ⟨235, 161, 4, 6, 70⟩,
  ⟨235, 162, 4, 6, 66⟩,
  ⟨235, 168, 4, 6, 68⟩,
  ⟨235, 169, 4, 6, 74⟩,
  ⟨235, 170, 4, 6, 72⟩,
  ⟨236, 4, 6, 6, 32⟩,
  ⟨236, 8, 6, 4, 32⟩,
  ⟨236, 32, 6, 4, 32⟩,
  ⟨236, 36, 6, 6, 50⟩,
  ⟨236, 40, 6, 6, 52⟩,
  ⟨236, 64, 6, 6, 32⟩,
  ⟨236, 68, 4, 8, 48⟩,
  ⟨236, 72, 4, 6, 50⟩,
  ⟨236, 128, 6, 6, 32⟩,
  ⟨236, 132, 6, 6, 52⟩,
  ⟨236, 136, 6, 6, 50⟩,
  ⟨236, 160, 6, 6, 50⟩,
  ⟨236, 164, 4, 6, 60⟩,
  ⟨236, 168, 6, 6, 62⟩,
  ⟨237, 1, 6, 2, 36⟩,
  ⟨237, 4, 6, 4, 38⟩,
  ⟨237, 5, 4, 4, 60⟩,
  ⟨237, 8, 6, 4, 38⟩,
  ⟨237, 9, 4, 4, 58⟩,
  ⟨237, 32, 6, 4, 38⟩,
  ⟨237, 33, 4, 4, 58⟩,
  ⟨237, 36, 4, 6, 58⟩,
  ⟨237, 37, 4, 6, 68⟩,
  ⟨237, 40, 4, 6, 60⟩,
  ⟨237, 41, 4, 6, 70⟩,
  ⟨237, 64, 4, 6, 36⟩,
  ⟨237, 65, 4, 6, 54⟩,
  ⟨237, 68, 4, 6, 54⟩,
  ⟨237, 69, 4, 6, 66⟩,
  ⟨237, 72, 4, 6, 54⟩,
  ⟨237, 73, 3, 6, 64⟩,
  ⟨237, 128, 6, 4, 38⟩,
  ⟨237, 129, 4, 4, 60⟩,
  ⟨237, 132, 4, 6, 58⟩,
  ⟨237, 133, 4, 6, 70⟩,
  ⟨237, 136, 4, 6, 58⟩,
  ⟨237, 137, 4, 6, 68⟩,
  ⟨237, 160, 4, 6, 58⟩,
  ⟨237, 161, 4, 6, 68⟩,
  ⟨237, 164, 4, 6, 66⟩,
  ⟨237, 165, 4, 6, 72⟩,
  ⟨237, 168, 4, 6, 70⟩,
  ⟨237, 169, 4, 6, 74⟩]

theorem erdos1011PriceS9A4L9Range235Keys : erdos1011PriceS9A4L9Range235Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range235Domain 235 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range235Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range235Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range235 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range235Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range235Keys erdos1011PriceS9A4L9Range235Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range235
