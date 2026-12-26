import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range984Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range984Table : List Erdos1011PriceWitness := [
  ⟨984, 8, 6, 6, 40⟩,
  ⟨984, 16, 6, 4, 40⟩,
  ⟨984, 64, 6, 4, 40⟩,
  ⟨984, 72, 6, 6, 64⟩,
  ⟨984, 80, 6, 6, 66⟩,
  ⟨984, 128, 6, 6, 40⟩,
  ⟨984, 136, 6, 8, 66⟩,
  ⟨984, 144, 6, 6, 66⟩,
  ⟨984, 256, 6, 6, 40⟩,
  ⟨984, 264, 6, 6, 66⟩,
  ⟨984, 272, 6, 6, 64⟩,
  ⟨984, 320, 6, 6, 64⟩,
  ⟨984, 328, 6, 6, 80⟩,
  ⟨984, 336, 6, 6, 82⟩,
  ⟨984, 512, 6, 6, 40⟩,
  ⟨984, 520, 6, 8, 66⟩,
  ⟨984, 528, 6, 6, 66⟩,
  ⟨984, 576, 6, 6, 66⟩,
  ⟨984, 584, 4, 8, 78⟩,
  ⟨984, 592, 4, 8, 80⟩,
  ⟨984, 640, 4, 8, 60⟩,
  ⟨984, 648, 4, 8, 68⟩,
  ⟨984, 656, 4, 8, 70⟩,
  ⟨984, 768, 6, 8, 66⟩,
  ⟨984, 776, 4, 8, 76⟩,
  ⟨984, 784, 4, 8, 78⟩,
  ⟨984, 832, 4, 8, 78⟩,
  ⟨984, 840, 4, 8, 78⟩,
  ⟨984, 848, 4, 8, 80⟩,
  ⟨985, 1, 6, 4, 42⟩,
  ⟨985, 8, 6, 4, 42⟩,
  ⟨985, 9, 4, 6, 64⟩,
  ⟨985, 16, 6, 4, 40⟩,
  ⟨985, 17, 4, 4, 66⟩,
  ⟨985, 64, 6, 4, 40⟩,
  ⟨985, 65, 4, 4, 66⟩,
  ⟨985, 72, 4, 4, 66⟩,
  ⟨985, 73, 4, 6, 78⟩,
  ⟨985, 80, 4, 4, 68⟩,
  ⟨985, 81, 4, 6, 82⟩,
  ⟨985, 128, 4, 6, 42⟩,
  ⟨985, 129, 4, 6, 64⟩,
  ⟨985, 136, 4, 6, 64⟩,
  ⟨985, 137, 4, 6, 80⟩,
  ⟨985, 144, 4, 6, 64⟩,
  ⟨985, 145, 4, 6, 80⟩,
  ⟨985, 256, 4, 6, 42⟩,
  ⟨985, 264, 4, 6, 64⟩,
  ⟨985, 272, 4, 6, 64⟩,
  ⟨985, 320, 4, 6, 64⟩,
  ⟨985, 328, 4, 6, 80⟩,
  ⟨985, 336, 4, 6, 82⟩,
  ⟨985, 512, 4, 6, 42⟩,
  ⟨985, 513, 4, 6, 64⟩,
  ⟨985, 520, 4, 6, 64⟩,
  ⟨985, 521, 4, 6, 80⟩,
  ⟨985, 528, 4, 6, 64⟩,
  ⟨985, 529, 4, 6, 80⟩,
  ⟨985, 576, 4, 6, 64⟩,
  ⟨985, 577, 4, 6, 80⟩,
  ⟨985, 584, 4, 6, 80⟩,
  ⟨985, 585, 3, 8, 88⟩,
  ⟨985, 592, 4, 6, 82⟩,
  ⟨985, 593, 4, 8, 90⟩,
  ⟨985, 640, 4, 6, 64⟩,
  ⟨985, 641, 4, 8, 78⟩,
  ⟨985, 648, 3, 8, 78⟩,
  ⟨985, 649, 3, 8, 81⟩,
  ⟨985, 656, 4, 8, 80⟩,
  ⟨985, 657, 3, 8, 86⟩,
  ⟨985, 768, 4, 6, 64⟩,
  ⟨985, 776, 4, 8, 78⟩,
  ⟨985, 784, 4, 8, 80⟩,
  ⟨985, 832, 4, 8, 80⟩,
  ⟨985, 840, 3, 8, 86⟩,
  ⟨985, 848, 4, 8, 88⟩]

theorem erdos1011PriceS10A4L9Range984Keys : erdos1011PriceS10A4L9Range984Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range984Domain 984 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range984Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range984Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range984 {R J : Nat}
    (hR : 984 ≤ R ∧ R < 986) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range984Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range984Keys erdos1011PriceS10A4L9Range984Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range984
