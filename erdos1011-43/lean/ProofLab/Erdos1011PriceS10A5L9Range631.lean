import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range631Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range631Table : List Erdos1011PriceWitness := [
  ⟨631, 1, 6, 4, 42⟩,
  ⟨631, 2, 4, 6, 42⟩,
  ⟨631, 4, 6, 4, 40⟩,
  ⟨631, 5, 4, 4, 66⟩,
  ⟨631, 16, 6, 4, 40⟩,
  ⟨631, 17, 4, 4, 66⟩,
  ⟨631, 18, 4, 6, 64⟩,
  ⟨631, 20, 4, 4, 68⟩,
  ⟨631, 21, 4, 6, 82⟩,
  ⟨631, 32, 4, 6, 42⟩,
  ⟨631, 33, 4, 6, 64⟩,
  ⟨631, 34, 4, 6, 64⟩,
  ⟨631, 36, 4, 6, 64⟩,
  ⟨631, 37, 4, 6, 80⟩,
  ⟨631, 64, 6, 4, 42⟩,
  ⟨631, 65, 4, 6, 64⟩,
  ⟨631, 66, 4, 6, 64⟩,
  ⟨631, 68, 4, 4, 66⟩,
  ⟨631, 69, 4, 6, 78⟩,
  ⟨631, 80, 4, 4, 66⟩,
  ⟨631, 81, 4, 6, 78⟩,
  ⟨631, 82, 4, 6, 80⟩,
  ⟨631, 84, 4, 6, 82⟩,
  ⟨631, 85, 4, 6, 90⟩,
  ⟨631, 512, 4, 6, 42⟩,
  ⟨631, 513, 4, 6, 64⟩,
  ⟨631, 514, 4, 6, 64⟩,
  ⟨631, 516, 4, 6, 64⟩,
  ⟨631, 517, 4, 6, 80⟩,
  ⟨631, 528, 4, 6, 64⟩,
  ⟨631, 529, 4, 6, 80⟩,
  ⟨631, 530, 4, 8, 80⟩,
  ⟨631, 532, 4, 6, 82⟩,
  ⟨631, 533, 4, 8, 92⟩,
  ⟨631, 544, 4, 6, 64⟩,
  ⟨631, 545, 4, 8, 80⟩,
  ⟨631, 546, 3, 8, 78⟩,
  ⟨631, 548, 4, 8, 80⟩,
  ⟨631, 549, 3, 8, 90⟩,
  ⟨631, 576, 4, 6, 64⟩,
  ⟨631, 577, 4, 6, 80⟩,
  ⟨631, 578, 4, 8, 80⟩,
  ⟨631, 580, 4, 6, 80⟩,
  ⟨631, 581, 4, 8, 88⟩,
  ⟨631, 592, 4, 6, 80⟩,
  ⟨631, 593, 4, 8, 88⟩,
  ⟨631, 594, 3, 8, 90⟩,
  ⟨631, 596, 4, 8, 92⟩,
  ⟨631, 597, 4, 8, 94⟩,
  ⟨632, 8, 6, 6, 36⟩,
  ⟨632, 16, 6, 6, 36⟩,
  ⟨632, 32, 6, 6, 36⟩,
  ⟨632, 40, 6, 8, 56⟩,
  ⟨632, 64, 6, 6, 36⟩,
  ⟨632, 72, 6, 6, 56⟩,
  ⟨632, 80, 6, 8, 56⟩,
  ⟨632, 512, 6, 6, 36⟩,
  ⟨632, 520, 6, 8, 56⟩,
  ⟨632, 528, 6, 8, 56⟩,
  ⟨632, 544, 6, 8, 56⟩,
  ⟨632, 552, 6, 10, 68⟩,
  ⟨632, 576, 6, 8, 56⟩,
  ⟨632, 584, 6, 8, 66⟩,
  ⟨632, 592, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range631Keys : erdos1011PriceS10A5L9Range631Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range631Domain 631 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range631Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range631Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range631 {R J : Nat}
    (hR : 631 ≤ R ∧ R < 633) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range631Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range631Keys erdos1011PriceS10A5L9Range631Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range631
