import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange581Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange581Table : List Erdos1011PriceWitness := [
  ⟨581, 1, 10, 8, 42⟩,
  ⟨581, 4, 10, 8, 40⟩,
  ⟨581, 5, 10, 10, 62⟩,
  ⟨581, 64, 10, 10, 42⟩,
  ⟨581, 68, 10, 10, 62⟩,
  ⟨581, 512, 8, 10, 42⟩,
  ⟨581, 513, 8, 10, 60⟩,
  ⟨581, 516, 8, 10, 60⟩,
  ⟨581, 517, 8, 12, 64⟩,
  ⟨581, 576, 8, 12, 58⟩,
  ⟨581, 580, 8, 12, 62⟩,
  ⟨582, 2, 10, 8, 42⟩,
  ⟨582, 4, 10, 10, 42⟩,
  ⟨582, 64, 10, 8, 40⟩,
  ⟨582, 66, 10, 10, 62⟩,
  ⟨582, 68, 10, 10, 62⟩,
  ⟨582, 512, 8, 10, 42⟩,
  ⟨582, 514, 8, 10, 60⟩,
  ⟨582, 516, 8, 12, 58⟩,
  ⟨582, 576, 8, 10, 60⟩,
  ⟨582, 578, 8, 12, 64⟩,
  ⟨582, 580, 8, 12, 62⟩,
  ⟨583, 1, 8, 8, 46⟩,
  ⟨583, 2, 8, 8, 46⟩,
  ⟨583, 4, 8, 8, 46⟩,
  ⟨583, 5, 8, 10, 72⟩,
  ⟨583, 64, 8, 8, 46⟩,
  ⟨583, 66, 8, 10, 72⟩,
  ⟨583, 68, 8, 8, 72⟩,
  ⟨583, 512, 8, 8, 46⟩,
  ⟨583, 513, 8, 10, 72⟩,
  ⟨583, 514, 8, 10, 72⟩,
  ⟨583, 516, 8, 10, 72⟩,
  ⟨583, 517, 8, 10, 86⟩,
  ⟨583, 576, 8, 10, 72⟩,
  ⟨583, 578, 8, 10, 86⟩,
  ⟨583, 580, 8, 10, 84⟩,
  ⟨584, 8, 10, 10, 34⟩,
  ⟨584, 64, 10, 10, 34⟩,
  ⟨584, 72, 10, 10, 44⟩,
  ⟨584, 512, 10, 12, 32⟩,
  ⟨584, 520, 8, 12, 44⟩,
  ⟨584, 576, 8, 12, 44⟩,
  ⟨584, 584, 0, 12, 36⟩,
  ⟨585, 1, 10, 10, 40⟩,
  ⟨585, 8, 10, 8, 40⟩,
  ⟨585, 9, 10, 10, 60⟩,
  ⟨585, 64, 10, 10, 40⟩,
  ⟨585, 72, 10, 10, 60⟩,
  ⟨585, 512, 10, 10, 40⟩,
  ⟨585, 513, 8, 10, 62⟩,
  ⟨585, 520, 8, 10, 62⟩,
  ⟨585, 521, 8, 12, 64⟩,
  ⟨585, 576, 8, 10, 62⟩,
  ⟨585, 584, 8, 12, 64⟩,
  ⟨586, 2, 10, 8, 42⟩,
  ⟨586, 8, 10, 8, 44⟩,
  ⟨586, 10, 10, 8, 64⟩,
  ⟨586, 64, 10, 8, 44⟩,
  ⟨586, 66, 10, 8, 64⟩,
  ⟨586, 72, 10, 8, 64⟩,
  ⟨586, 74, 10, 10, 64⟩,
  ⟨586, 512, 8, 12, 40⟩,
  ⟨586, 514, 8, 10, 60⟩,
  ⟨586, 520, 8, 12, 58⟩,
  ⟨586, 522, 8, 12, 62⟩,
  ⟨586, 576, 8, 12, 58⟩,
  ⟨586, 578, 8, 12, 62⟩,
  ⟨586, 584, 6, 12, 58⟩,
  ⟨586, 586, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange581Keys : erdos1011PriceS10A6L7EdgeRange581Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange581Domain 581 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange581Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange581Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange581 {R J : Nat}
    (hR : 581 ≤ R ∧ R < 587) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange581Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange581Keys erdos1011PriceS10A6L7EdgeRange581Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange581
