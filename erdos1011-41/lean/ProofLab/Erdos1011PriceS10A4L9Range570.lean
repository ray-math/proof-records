import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range570Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range570Table : List Erdos1011PriceWitness := [
  ⟨570, 2, 8, 4, 38⟩,
  ⟨570, 8, 8, 6, 38⟩,
  ⟨570, 10, 8, 6, 62⟩,
  ⟨570, 16, 6, 8, 40⟩,
  ⟨570, 18, 6, 8, 60⟩,
  ⟨570, 32, 8, 6, 40⟩,
  ⟨570, 34, 6, 6, 62⟩,
  ⟨570, 40, 6, 6, 64⟩,
  ⟨570, 42, 6, 8, 72⟩,
  ⟨570, 512, 6, 8, 40⟩,
  ⟨570, 514, 6, 8, 60⟩,
  ⟨570, 520, 6, 8, 60⟩,
  ⟨570, 522, 6, 8, 68⟩,
  ⟨570, 528, 6, 8, 54⟩,
  ⟨570, 530, 6, 8, 62⟩,
  ⟨570, 544, 6, 8, 58⟩,
  ⟨570, 546, 6, 8, 66⟩,
  ⟨570, 552, 6, 8, 66⟩,
  ⟨570, 554, 6, 8, 62⟩,
  ⟨571, 1, 6, 6, 40⟩,
  ⟨571, 2, 6, 4, 40⟩,
  ⟨571, 8, 6, 4, 40⟩,
  ⟨571, 9, 6, 6, 64⟩,
  ⟨571, 10, 6, 6, 66⟩,
  ⟨571, 16, 6, 6, 40⟩,
  ⟨571, 17, 6, 8, 66⟩,
  ⟨571, 18, 6, 6, 66⟩,
  ⟨571, 32, 6, 6, 40⟩,
  ⟨571, 33, 6, 6, 66⟩,
  ⟨571, 34, 6, 6, 64⟩,
  ⟨571, 40, 6, 6, 64⟩,
  ⟨571, 41, 6, 6, 80⟩,
  ⟨571, 42, 6, 6, 82⟩,
  ⟨571, 512, 6, 6, 40⟩,
  ⟨571, 513, 6, 8, 66⟩,
  ⟨571, 514, 6, 6, 66⟩,
  ⟨571, 520, 6, 6, 66⟩,
  ⟨571, 521, 4, 8, 78⟩,
  ⟨571, 522, 4, 8, 80⟩,
  ⟨571, 528, 4, 8, 60⟩,
  ⟨571, 529, 4, 8, 68⟩,
  ⟨571, 530, 4, 8, 70⟩,
  ⟨571, 544, 6, 8, 66⟩,
  ⟨571, 545, 4, 8, 76⟩,
  ⟨571, 546, 4, 8, 78⟩,
  ⟨571, 552, 4, 8, 78⟩,
  ⟨571, 553, 4, 8, 78⟩,
  ⟨571, 554, 4, 8, 80⟩,
  ⟨572, 4, 6, 6, 36⟩,
  ⟨572, 8, 6, 6, 36⟩,
  ⟨572, 16, 6, 6, 36⟩,
  ⟨572, 20, 6, 8, 56⟩,
  ⟨572, 32, 6, 6, 36⟩,
  ⟨572, 36, 6, 6, 56⟩,
  ⟨572, 40, 6, 8, 56⟩,
  ⟨572, 512, 6, 6, 36⟩,
  ⟨572, 516, 6, 8, 56⟩,
  ⟨572, 520, 6, 8, 54⟩,
  ⟨572, 528, 6, 8, 54⟩,
  ⟨572, 532, 6, 8, 62⟩,
  ⟨572, 544, 6, 8, 56⟩,
  ⟨572, 548, 6, 8, 64⟩,
  ⟨572, 552, 6, 8, 62⟩]

theorem erdos1011PriceS10A4L9Range570Keys : erdos1011PriceS10A4L9Range570Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range570Domain 570 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range570Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range570Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range570 {R J : Nat}
    (hR : 570 ≤ R ∧ R < 573) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range570Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range570Keys erdos1011PriceS10A4L9Range570Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range570
