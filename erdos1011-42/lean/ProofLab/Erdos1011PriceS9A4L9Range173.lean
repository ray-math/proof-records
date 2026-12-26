import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range173Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range173Table : List Erdos1011PriceWitness := [
  ⟨173, 1, 6, 4, 34⟩,
  ⟨173, 4, 6, 6, 34⟩,
  ⟨173, 5, 4, 6, 54⟩,
  ⟨173, 8, 6, 6, 34⟩,
  ⟨173, 9, 4, 6, 52⟩,
  ⟨173, 32, 6, 4, 34⟩,
  ⟨173, 33, 6, 4, 52⟩,
  ⟨173, 36, 4, 6, 52⟩,
  ⟨173, 37, 4, 6, 58⟩,
  ⟨173, 40, 4, 6, 54⟩,
  ⟨173, 41, 4, 6, 58⟩,
  ⟨173, 128, 6, 4, 34⟩,
  ⟨173, 129, 6, 6, 52⟩,
  ⟨173, 132, 4, 6, 52⟩,
  ⟨173, 133, 4, 6, 60⟩,
  ⟨173, 136, 4, 6, 52⟩,
  ⟨173, 137, 4, 6, 56⟩,
  ⟨173, 160, 6, 6, 52⟩,
  ⟨173, 161, 6, 6, 58⟩,
  ⟨173, 164, 4, 6, 56⟩,
  ⟨173, 165, 4, 6, 58⟩,
  ⟨173, 168, 4, 6, 60⟩,
  ⟨173, 169, 4, 6, 58⟩,
  ⟨174, 2, 6, 6, 36⟩,
  ⟨174, 4, 6, 8, 34⟩,
  ⟨174, 8, 6, 6, 36⟩,
  ⟨174, 10, 6, 6, 56⟩,
  ⟨174, 32, 6, 4, 34⟩,
  ⟨174, 34, 6, 6, 54⟩,
  ⟨174, 36, 6, 6, 54⟩,
  ⟨174, 40, 6, 6, 54⟩,
  ⟨174, 42, 6, 6, 64⟩,
  ⟨174, 128, 6, 4, 36⟩,
  ⟨174, 130, 6, 6, 54⟩,
  ⟨174, 132, 4, 8, 54⟩,
  ⟨174, 136, 6, 6, 54⟩,
  ⟨174, 138, 6, 6, 62⟩,
  ⟨174, 160, 6, 4, 54⟩,
  ⟨174, 162, 6, 6, 60⟩,
  ⟨174, 164, 4, 8, 62⟩,
  ⟨174, 168, 6, 6, 62⟩,
  ⟨174, 170, 6, 8, 60⟩,
  ⟨175, 1, 6, 4, 40⟩,
  ⟨175, 2, 6, 6, 40⟩,
  ⟨175, 4, 6, 6, 40⟩,
  ⟨175, 5, 4, 6, 60⟩,
  ⟨175, 8, 6, 4, 40⟩,
  ⟨175, 9, 4, 6, 64⟩,
  ⟨175, 10, 4, 6, 60⟩,
  ⟨175, 32, 6, 2, 38⟩,
  ⟨175, 33, 6, 4, 62⟩,
  ⟨175, 34, 4, 6, 60⟩,
  ⟨175, 36, 4, 6, 60⟩,
  ⟨175, 37, 4, 6, 70⟩,
  ⟨175, 40, 6, 4, 64⟩,
  ⟨175, 41, 4, 6, 74⟩,
  ⟨175, 42, 4, 6, 72⟩,
  ⟨175, 128, 6, 2, 38⟩,
  ⟨175, 129, 6, 4, 64⟩,
  ⟨175, 130, 4, 6, 60⟩,
  ⟨175, 132, 4, 6, 60⟩,
  ⟨175, 133, 4, 6, 72⟩,
  ⟨175, 136, 6, 4, 62⟩,
  ⟨175, 137, 4, 6, 74⟩,
  ⟨175, 138, 4, 6, 70⟩,
  ⟨175, 160, 6, 4, 60⟩,
  ⟨175, 161, 4, 4, 76⟩,
  ⟨175, 162, 4, 6, 70⟩,
  ⟨175, 164, 4, 6, 70⟩,
  ⟨175, 165, 4, 6, 76⟩,
  ⟨175, 168, 4, 4, 76⟩,
  ⟨175, 169, 4, 6, 78⟩,
  ⟨175, 170, 4, 6, 76⟩,
  ⟨176, 16, 6, 8, 22⟩,
  ⟨176, 32, 8, 6, 24⟩,
  ⟨176, 128, 8, 6, 22⟩,
  ⟨176, 144, 6, 8, 30⟩,
  ⟨176, 160, 8, 8, 32⟩]

theorem erdos1011PriceS9A4L9Range173Keys : erdos1011PriceS9A4L9Range173Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range173Domain 173 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range173Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range173Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range173 {R J : Nat}
    (hR : 173 ≤ R ∧ R < 177) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range173Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range173Keys erdos1011PriceS9A4L9Range173Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range173
