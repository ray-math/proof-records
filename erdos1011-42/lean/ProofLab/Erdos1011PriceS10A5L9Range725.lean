import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range725Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range725Table : List Erdos1011PriceWitness := [
  ⟨725, 1, 8, 4, 48⟩,
  ⟨725, 4, 8, 4, 48⟩,
  ⟨725, 5, 6, 6, 76⟩,
  ⟨725, 16, 8, 4, 48⟩,
  ⟨725, 17, 6, 4, 76⟩,
  ⟨725, 20, 6, 6, 76⟩,
  ⟨725, 21, 6, 6, 88⟩,
  ⟨725, 64, 8, 6, 50⟩,
  ⟨725, 65, 6, 6, 76⟩,
  ⟨725, 68, 6, 6, 76⟩,
  ⟨725, 69, 6, 6, 88⟩,
  ⟨725, 80, 6, 6, 78⟩,
  ⟨725, 81, 6, 6, 90⟩,
  ⟨725, 84, 6, 6, 92⟩,
  ⟨725, 85, 6, 6, 94⟩,
  ⟨725, 128, 8, 6, 50⟩,
  ⟨725, 129, 6, 6, 78⟩,
  ⟨725, 132, 6, 6, 76⟩,
  ⟨725, 133, 6, 6, 92⟩,
  ⟨725, 144, 6, 6, 76⟩,
  ⟨725, 145, 6, 6, 90⟩,
  ⟨725, 148, 6, 6, 88⟩,
  ⟨725, 149, 6, 6, 94⟩,
  ⟨725, 512, 6, 8, 44⟩,
  ⟨725, 513, 6, 8, 70⟩,
  ⟨725, 516, 6, 8, 70⟩,
  ⟨725, 517, 4, 8, 84⟩,
  ⟨725, 528, 6, 8, 70⟩,
  ⟨725, 529, 4, 8, 84⟩,
  ⟨725, 532, 4, 8, 84⟩,
  ⟨725, 533, 4, 8, 86⟩,
  ⟨725, 576, 4, 8, 68⟩,
  ⟨725, 577, 4, 8, 78⟩,
  ⟨725, 580, 4, 8, 78⟩,
  ⟨725, 581, 4, 8, 80⟩,
  ⟨725, 592, 4, 8, 80⟩,
  ⟨725, 593, 4, 8, 82⟩,
  ⟨725, 596, 4, 8, 84⟩,
  ⟨725, 597, 4, 8, 80⟩,
  ⟨725, 640, 4, 8, 68⟩,
  ⟨725, 641, 4, 8, 80⟩,
  ⟨725, 644, 4, 8, 78⟩,
  ⟨725, 645, 4, 8, 84⟩,
  ⟨725, 656, 4, 8, 78⟩,
  ⟨725, 657, 4, 8, 82⟩,
  ⟨725, 660, 4, 8, 80⟩,
  ⟨725, 661, 4, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range725Keys : erdos1011PriceS10A5L9Range725Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range725Domain 725 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range725Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range725Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range725 {R J : Nat}
    (hR : 725 ≤ R ∧ R < 726) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range725Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range725Keys erdos1011PriceS10A5L9Range725Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range725
