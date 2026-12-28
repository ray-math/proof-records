import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range714Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range714Table : List Erdos1011PriceWitness := [
  ⟨714, 2, 8, 6, 38⟩,
  ⟨714, 8, 8, 6, 38⟩,
  ⟨714, 10, 8, 6, 62⟩,
  ⟨714, 64, 8, 8, 40⟩,
  ⟨714, 66, 6, 8, 64⟩,
  ⟨714, 72, 6, 6, 64⟩,
  ⟨714, 74, 6, 8, 72⟩,
  ⟨714, 128, 8, 8, 40⟩,
  ⟨714, 130, 6, 6, 64⟩,
  ⟨714, 136, 6, 8, 64⟩,
  ⟨714, 138, 6, 8, 72⟩,
  ⟨714, 512, 6, 8, 40⟩,
  ⟨714, 514, 6, 8, 60⟩,
  ⟨714, 520, 6, 8, 60⟩,
  ⟨714, 522, 6, 8, 70⟩,
  ⟨714, 576, 6, 8, 60⟩,
  ⟨714, 578, 6, 8, 70⟩,
  ⟨714, 584, 6, 8, 68⟩,
  ⟨714, 586, 6, 10, 68⟩,
  ⟨714, 640, 6, 8, 60⟩,
  ⟨714, 642, 6, 8, 68⟩,
  ⟨714, 648, 6, 8, 70⟩,
  ⟨714, 650, 6, 10, 68⟩,
  ⟨715, 1, 6, 6, 42⟩,
  ⟨715, 2, 6, 6, 42⟩,
  ⟨715, 8, 6, 4, 42⟩,
  ⟨715, 9, 6, 6, 66⟩,
  ⟨715, 10, 6, 6, 68⟩,
  ⟨715, 64, 6, 6, 42⟩,
  ⟨715, 65, 6, 6, 68⟩,
  ⟨715, 66, 6, 6, 68⟩,
  ⟨715, 72, 6, 6, 66⟩,
  ⟨715, 73, 6, 6, 80⟩,
  ⟨715, 74, 6, 8, 82⟩,
  ⟨715, 128, 6, 6, 42⟩,
  ⟨715, 129, 6, 6, 70⟩,
  ⟨715, 130, 6, 6, 66⟩,
  ⟨715, 136, 6, 6, 66⟩,
  ⟨715, 137, 6, 6, 84⟩,
  ⟨715, 138, 6, 6, 82⟩,
  ⟨715, 512, 6, 8, 40⟩,
  ⟨715, 513, 6, 8, 66⟩,
  ⟨715, 514, 6, 8, 66⟩,
  ⟨715, 520, 6, 8, 66⟩,
  ⟨715, 521, 4, 8, 78⟩,
  ⟨715, 522, 4, 8, 80⟩,
  ⟨715, 576, 4, 8, 64⟩,
  ⟨715, 577, 4, 8, 74⟩,
  ⟨715, 578, 4, 8, 74⟩,
  ⟨715, 584, 4, 8, 74⟩,
  ⟨715, 585, 4, 8, 76⟩,
  ⟨715, 586, 4, 8, 80⟩,
  ⟨715, 640, 6, 8, 66⟩,
  ⟨715, 641, 4, 8, 80⟩,
  ⟨715, 642, 4, 8, 76⟩,
  ⟨715, 648, 4, 8, 78⟩,
  ⟨715, 649, 4, 8, 84⟩,
  ⟨715, 650, 4, 8, 82⟩,
  ⟨716, 4, 6, 6, 38⟩,
  ⟨716, 8, 6, 6, 38⟩,
  ⟨716, 64, 6, 6, 38⟩,
  ⟨716, 68, 6, 8, 58⟩,
  ⟨716, 72, 6, 8, 56⟩,
  ⟨716, 128, 6, 6, 38⟩,
  ⟨716, 132, 6, 6, 60⟩,
  ⟨716, 136, 6, 8, 58⟩,
  ⟨716, 512, 6, 8, 36⟩,
  ⟨716, 516, 6, 8, 56⟩,
  ⟨716, 520, 6, 8, 56⟩,
  ⟨716, 576, 6, 8, 56⟩,
  ⟨716, 580, 6, 8, 68⟩,
  ⟨716, 584, 6, 8, 66⟩,
  ⟨716, 640, 6, 8, 56⟩,
  ⟨716, 644, 6, 8, 68⟩,
  ⟨716, 648, 6, 8, 68⟩]

theorem erdos1011PriceS10A5L9Range714Keys : erdos1011PriceS10A5L9Range714Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range714Domain 714 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range714Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range714Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range714 {R J : Nat}
    (hR : 714 ≤ R ∧ R < 717) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range714Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range714Keys erdos1011PriceS10A5L9Range714Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range714
