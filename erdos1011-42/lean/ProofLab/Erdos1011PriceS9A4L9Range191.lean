import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range191Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range191Table : List Erdos1011PriceWitness := [
  ⟨191, 1, 4, 2, 36⟩,
  ⟨191, 2, 4, 4, 36⟩,
  ⟨191, 4, 4, 4, 36⟩,
  ⟨191, 5, 4, 4, 58⟩,
  ⟨191, 8, 4, 4, 36⟩,
  ⟨191, 9, 4, 4, 58⟩,
  ⟨191, 10, 3, 6, 58⟩,
  ⟨191, 16, 4, 4, 36⟩,
  ⟨191, 17, 4, 4, 58⟩,
  ⟨191, 18, 3, 6, 56⟩,
  ⟨191, 20, 3, 6, 58⟩,
  ⟨191, 21, 3, 6, 71⟩,
  ⟨191, 32, 4, 2, 36⟩,
  ⟨191, 33, 4, 4, 56⟩,
  ⟨191, 34, 4, 4, 58⟩,
  ⟨191, 36, 4, 4, 58⟩,
  ⟨191, 37, 4, 6, 72⟩,
  ⟨191, 40, 4, 4, 58⟩,
  ⟨191, 41, 4, 6, 72⟩,
  ⟨191, 42, 3, 6, 71⟩,
  ⟨191, 128, 4, 0, 34⟩,
  ⟨191, 129, 4, 2, 56⟩,
  ⟨191, 130, 4, 4, 56⟩,
  ⟨191, 132, 4, 4, 56⟩,
  ⟨191, 133, 4, 4, 72⟩,
  ⟨191, 136, 4, 4, 56⟩,
  ⟨191, 137, 4, 4, 72⟩,
  ⟨191, 138, 3, 6, 70⟩,
  ⟨191, 144, 4, 4, 56⟩,
  ⟨191, 145, 3, 5, 72⟩,
  ⟨191, 146, 3, 6, 68⟩,
  ⟨191, 148, 3, 6, 70⟩,
  ⟨191, 149, 3, 6, 79⟩,
  ⟨191, 160, 4, 2, 56⟩,
  ⟨191, 161, 4, 4, 70⟩,
  ⟨191, 162, 3, 5, 72⟩,
  ⟨191, 164, 4, 4, 72⟩,
  ⟨191, 165, 4, 6, 80⟩,
  ⟨191, 168, 4, 4, 72⟩,
  ⟨191, 169, 4, 6, 80⟩,
  ⟨191, 170, 3, 6, 79⟩,
  ⟨192, 64, 8, 8, 16⟩,
  ⟨192, 128, 8, 8, 16⟩,
  ⟨193, 1, 8, 6, 22⟩,
  ⟨193, 64, 6, 8, 22⟩,
  ⟨193, 65, 6, 8, 30⟩,
  ⟨193, 128, 8, 6, 24⟩,
  ⟨193, 129, 8, 8, 32⟩,
  ⟨194, 2, 8, 6, 24⟩,
  ⟨194, 64, 8, 8, 24⟩,
  ⟨194, 66, 8, 8, 32⟩,
  ⟨194, 128, 8, 8, 24⟩,
  ⟨194, 130, 6, 8, 32⟩,
  ⟨195, 1, 6, 6, 28⟩,
  ⟨195, 2, 6, 6, 28⟩,
  ⟨195, 64, 6, 6, 28⟩,
  ⟨195, 65, 6, 6, 42⟩,
  ⟨195, 66, 6, 8, 40⟩,
  ⟨195, 128, 6, 6, 28⟩,
  ⟨195, 129, 6, 8, 44⟩,
  ⟨195, 130, 6, 6, 42⟩,
  ⟨196, 4, 8, 6, 22⟩,
  ⟨196, 64, 6, 8, 24⟩,
  ⟨196, 68, 6, 8, 32⟩,
  ⟨196, 128, 6, 8, 24⟩,
  ⟨196, 132, 6, 8, 32⟩,
  ⟨197, 1, 6, 4, 30⟩,
  ⟨197, 4, 6, 6, 30⟩,
  ⟨197, 5, 6, 6, 42⟩,
  ⟨197, 64, 6, 8, 28⟩,
  ⟨197, 65, 6, 6, 42⟩,
  ⟨197, 68, 6, 8, 42⟩,
  ⟨197, 69, 6, 8, 44⟩,
  ⟨197, 128, 6, 6, 30⟩,
  ⟨197, 129, 6, 6, 44⟩,
  ⟨197, 132, 6, 6, 42⟩,
  ⟨197, 133, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L9Range191Keys : erdos1011PriceS9A4L9Range191Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range191Domain 191 7 := by decide +kernel

theorem erdos1011PriceS9A4L9Range191Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range191Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range191 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 198) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range191Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range191Keys erdos1011PriceS9A4L9Range191Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range191
