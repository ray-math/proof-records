import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range717Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range717Table : List Erdos1011PriceWitness := [
  ⟨717, 1, 6, 4, 42⟩,
  ⟨717, 4, 6, 6, 44⟩,
  ⟨717, 5, 6, 6, 68⟩,
  ⟨717, 8, 6, 6, 44⟩,
  ⟨717, 9, 6, 6, 68⟩,
  ⟨717, 64, 6, 6, 44⟩,
  ⟨717, 65, 6, 6, 68⟩,
  ⟨717, 68, 6, 6, 70⟩,
  ⟨717, 69, 6, 6, 84⟩,
  ⟨717, 72, 6, 8, 68⟩,
  ⟨717, 73, 6, 6, 82⟩,
  ⟨717, 128, 6, 6, 44⟩,
  ⟨717, 129, 6, 6, 68⟩,
  ⟨717, 132, 6, 6, 68⟩,
  ⟨717, 133, 6, 6, 84⟩,
  ⟨717, 136, 6, 6, 70⟩,
  ⟨717, 137, 6, 6, 84⟩,
  ⟨717, 512, 6, 8, 42⟩,
  ⟨717, 513, 6, 6, 68⟩,
  ⟨717, 516, 6, 8, 68⟩,
  ⟨717, 517, 6, 8, 82⟩,
  ⟨717, 520, 4, 8, 68⟩,
  ⟨717, 521, 4, 8, 80⟩,
  ⟨717, 576, 4, 8, 68⟩,
  ⟨717, 577, 4, 8, 80⟩,
  ⟨717, 580, 4, 8, 78⟩,
  ⟨717, 581, 4, 8, 84⟩,
  ⟨717, 584, 4, 8, 74⟩,
  ⟨717, 585, 4, 8, 78⟩,
  ⟨717, 640, 6, 8, 68⟩,
  ⟨717, 641, 6, 8, 82⟩,
  ⟨717, 644, 4, 8, 80⟩,
  ⟨717, 645, 4, 8, 88⟩,
  ⟨717, 648, 4, 8, 78⟩,
  ⟨717, 649, 4, 8, 84⟩,
  ⟨718, 2, 6, 6, 36⟩,
  ⟨718, 4, 6, 6, 36⟩,
  ⟨718, 8, 6, 6, 36⟩,
  ⟨718, 10, 6, 6, 62⟩,
  ⟨718, 64, 6, 6, 36⟩,
  ⟨718, 66, 6, 6, 62⟩,
  ⟨718, 68, 6, 6, 64⟩,
  ⟨718, 72, 6, 6, 60⟩,
  ⟨718, 74, 6, 6, 78⟩,
  ⟨718, 128, 6, 6, 36⟩,
  ⟨718, 130, 6, 6, 60⟩,
  ⟨718, 132, 6, 6, 64⟩,
  ⟨718, 136, 6, 6, 62⟩,
  ⟨718, 138, 6, 6, 78⟩,
  ⟨718, 512, 6, 6, 36⟩,
  ⟨718, 514, 6, 6, 64⟩,
  ⟨718, 516, 4, 8, 64⟩,
  ⟨718, 520, 6, 6, 64⟩,
  ⟨718, 522, 4, 8, 78⟩,
  ⟨718, 576, 6, 6, 64⟩,
  ⟨718, 578, 4, 8, 78⟩,
  ⟨718, 580, 4, 8, 76⟩,
  ⟨718, 584, 4, 8, 76⟩,
  ⟨718, 586, 4, 8, 82⟩,
  ⟨718, 640, 6, 6, 64⟩,
  ⟨718, 642, 4, 8, 76⟩,
  ⟨718, 644, 4, 8, 76⟩,
  ⟨718, 648, 4, 8, 78⟩,
  ⟨718, 650, 4, 8, 82⟩]

theorem erdos1011PriceS10A5L9Range717Keys : erdos1011PriceS10A5L9Range717Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range717Domain 717 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range717Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range717Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range717 {R J : Nat}
    (hR : 717 ≤ R ∧ R < 719) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range717Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range717Keys erdos1011PriceS10A5L9Range717Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range717
