import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange526Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange526Table : List Erdos1011PriceWitness := [
  ⟨526, 2, 10, 8, 40⟩,
  ⟨526, 4, 10, 10, 40⟩,
  ⟨526, 8, 10, 8, 40⟩,
  ⟨526, 10, 10, 10, 60⟩,
  ⟨526, 512, 10, 10, 40⟩,
  ⟨526, 514, 8, 10, 62⟩,
  ⟨526, 516, 8, 12, 60⟩,
  ⟨526, 520, 8, 10, 62⟩,
  ⟨526, 522, 8, 12, 66⟩,
  ⟨527, 1, 8, 8, 46⟩,
  ⟨527, 2, 8, 8, 46⟩,
  ⟨527, 4, 8, 8, 46⟩,
  ⟨527, 5, 8, 10, 72⟩,
  ⟨527, 8, 8, 8, 46⟩,
  ⟨527, 9, 8, 8, 72⟩,
  ⟨527, 10, 8, 10, 72⟩,
  ⟨527, 512, 8, 8, 46⟩,
  ⟨527, 513, 8, 10, 72⟩,
  ⟨527, 514, 8, 10, 72⟩,
  ⟨527, 516, 8, 10, 72⟩,
  ⟨527, 517, 8, 10, 86⟩,
  ⟨527, 520, 8, 10, 72⟩,
  ⟨527, 521, 8, 10, 84⟩,
  ⟨527, 522, 8, 10, 86⟩,
  ⟨528, 16, 10, 10, 28⟩,
  ⟨528, 512, 10, 12, 22⟩,
  ⟨528, 528, 0, 12, 24⟩,
  ⟨529, 1, 10, 10, 34⟩,
  ⟨529, 16, 10, 10, 34⟩,
  ⟨529, 17, 10, 10, 44⟩,
  ⟨529, 512, 10, 12, 32⟩,
  ⟨529, 513, 8, 12, 44⟩,
  ⟨529, 528, 8, 12, 44⟩,
  ⟨529, 529, 0, 12, 36⟩,
  ⟨530, 2, 10, 10, 34⟩,
  ⟨530, 16, 10, 10, 34⟩,
  ⟨530, 18, 10, 10, 44⟩,
  ⟨530, 512, 10, 12, 32⟩,
  ⟨530, 514, 8, 12, 44⟩,
  ⟨530, 528, 8, 12, 44⟩,
  ⟨530, 530, 0, 12, 36⟩,
  ⟨531, 1, 10, 10, 40⟩,
  ⟨531, 2, 10, 10, 40⟩,
  ⟨531, 16, 10, 8, 40⟩,
  ⟨531, 17, 10, 10, 60⟩,
  ⟨531, 18, 10, 10, 60⟩,
  ⟨531, 512, 10, 10, 40⟩,
  ⟨531, 513, 8, 10, 62⟩,
  ⟨531, 514, 8, 10, 62⟩,
  ⟨531, 528, 8, 10, 62⟩,
  ⟨531, 529, 8, 12, 64⟩,
  ⟨531, 530, 8, 12, 64⟩,
  ⟨532, 4, 10, 8, 36⟩,
  ⟨532, 16, 10, 8, 36⟩,
  ⟨532, 20, 10, 10, 46⟩,
  ⟨532, 512, 8, 12, 32⟩,
  ⟨532, 516, 8, 12, 42⟩,
  ⟨532, 528, 8, 12, 42⟩,
  ⟨532, 532, 0, 12, 36⟩,
  ⟨533, 1, 10, 8, 44⟩,
  ⟨533, 4, 10, 8, 42⟩,
  ⟨533, 5, 10, 8, 64⟩,
  ⟨533, 16, 10, 8, 44⟩,
  ⟨533, 17, 10, 8, 64⟩,
  ⟨533, 20, 10, 8, 64⟩,
  ⟨533, 21, 10, 10, 64⟩,
  ⟨533, 512, 8, 12, 40⟩,
  ⟨533, 513, 8, 12, 58⟩,
  ⟨533, 516, 8, 10, 60⟩,
  ⟨533, 517, 8, 12, 62⟩,
  ⟨533, 528, 8, 12, 58⟩,
  ⟨533, 529, 6, 12, 58⟩,
  ⟨533, 532, 8, 12, 62⟩,
  ⟨533, 533, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange526Keys : erdos1011PriceS10A6L7EdgeRange526Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange526Domain 526 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange526Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange526Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange526 {R J : Nat}
    (hR : 526 ≤ R ∧ R < 534) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange526Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange526Keys erdos1011PriceS10A6L7EdgeRange526Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange526
