import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange591Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange591Table : List Erdos1011PriceWitness := [
  ⟨591, 1, 8, 8, 48⟩,
  ⟨591, 2, 8, 8, 48⟩,
  ⟨591, 4, 8, 8, 48⟩,
  ⟨591, 5, 6, 8, 80⟩,
  ⟨591, 8, 8, 6, 48⟩,
  ⟨591, 9, 6, 8, 80⟩,
  ⟨591, 10, 6, 8, 80⟩,
  ⟨591, 64, 8, 6, 48⟩,
  ⟨591, 66, 6, 8, 80⟩,
  ⟨591, 68, 6, 8, 80⟩,
  ⟨591, 72, 6, 8, 80⟩,
  ⟨591, 74, 6, 8, 96⟩,
  ⟨591, 512, 8, 8, 48⟩,
  ⟨591, 513, 6, 8, 80⟩,
  ⟨591, 514, 6, 8, 80⟩,
  ⟨591, 516, 6, 8, 80⟩,
  ⟨591, 517, 6, 10, 96⟩,
  ⟨591, 520, 6, 8, 80⟩,
  ⟨591, 521, 6, 10, 96⟩,
  ⟨591, 522, 6, 10, 96⟩,
  ⟨591, 576, 6, 8, 80⟩,
  ⟨591, 578, 6, 10, 96⟩,
  ⟨591, 580, 6, 10, 96⟩,
  ⟨591, 584, 6, 8, 96⟩,
  ⟨591, 586, 6, 10, 102⟩,
  ⟨592, 16, 10, 8, 36⟩,
  ⟨592, 64, 10, 8, 36⟩,
  ⟨592, 80, 10, 10, 46⟩,
  ⟨592, 512, 8, 12, 32⟩,
  ⟨592, 528, 8, 12, 42⟩,
  ⟨592, 576, 8, 12, 42⟩,
  ⟨592, 592, 0, 12, 36⟩,
  ⟨593, 1, 10, 10, 42⟩,
  ⟨593, 16, 10, 8, 40⟩,
  ⟨593, 17, 10, 10, 62⟩,
  ⟨593, 64, 10, 8, 42⟩,
  ⟨593, 80, 10, 10, 62⟩,
  ⟨593, 512, 8, 10, 42⟩,
  ⟨593, 513, 8, 12, 58⟩,
  ⟨593, 528, 8, 10, 60⟩,
  ⟨593, 529, 8, 12, 62⟩,
  ⟨593, 576, 8, 10, 60⟩,
  ⟨593, 592, 8, 12, 64⟩,
  ⟨594, 2, 10, 8, 44⟩,
  ⟨594, 16, 10, 8, 44⟩,
  ⟨594, 18, 10, 8, 64⟩,
  ⟨594, 64, 10, 8, 42⟩,
  ⟨594, 66, 10, 8, 64⟩,
  ⟨594, 80, 10, 8, 64⟩,
  ⟨594, 82, 10, 10, 64⟩,
  ⟨594, 512, 8, 12, 40⟩,
  ⟨594, 514, 8, 12, 58⟩,
  ⟨594, 528, 8, 12, 58⟩,
  ⟨594, 530, 6, 12, 58⟩,
  ⟨594, 576, 8, 10, 60⟩,
  ⟨594, 578, 8, 12, 62⟩,
  ⟨594, 592, 8, 12, 62⟩,
  ⟨594, 594, 0, 12, 48⟩,
  ⟨595, 1, 8, 10, 48⟩,
  ⟨595, 2, 8, 8, 50⟩,
  ⟨595, 16, 10, 6, 48⟩,
  ⟨595, 17, 8, 10, 74⟩,
  ⟨595, 18, 8, 8, 74⟩,
  ⟨595, 64, 10, 8, 48⟩,
  ⟨595, 66, 8, 8, 76⟩,
  ⟨595, 80, 8, 8, 76⟩,
  ⟨595, 82, 8, 10, 86⟩,
  ⟨595, 512, 8, 10, 48⟩,
  ⟨595, 513, 8, 10, 74⟩,
  ⟨595, 514, 8, 10, 74⟩,
  ⟨595, 528, 8, 10, 74⟩,
  ⟨595, 529, 8, 10, 86⟩,
  ⟨595, 530, 8, 10, 84⟩,
  ⟨595, 576, 8, 10, 74⟩,
  ⟨595, 578, 8, 10, 86⟩,
  ⟨595, 592, 8, 10, 86⟩,
  ⟨595, 594, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange591Keys : erdos1011PriceS10A6L7EdgeRange591Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange591Domain 591 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange591Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange591Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange591 {R J : Nat}
    (hR : 591 ≤ R ∧ R < 596) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange591Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange591Keys erdos1011PriceS10A6L7EdgeRange591Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange591
