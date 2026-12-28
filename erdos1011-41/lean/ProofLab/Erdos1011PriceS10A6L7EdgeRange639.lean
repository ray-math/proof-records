import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange639Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange639Table : List Erdos1011PriceWitness := [
  ⟨639, 1, 4, 4, 48⟩,
  ⟨639, 2, 4, 4, 48⟩,
  ⟨639, 4, 4, 4, 48⟩,
  ⟨639, 5, 4, 6, 74⟩,
  ⟨639, 8, 4, 4, 48⟩,
  ⟨639, 9, 4, 6, 74⟩,
  ⟨639, 10, 4, 6, 74⟩,
  ⟨639, 16, 4, 4, 48⟩,
  ⟨639, 17, 4, 6, 74⟩,
  ⟨639, 18, 4, 6, 74⟩,
  ⟨639, 20, 4, 6, 74⟩,
  ⟨639, 21, 4, 8, 96⟩,
  ⟨639, 32, 4, 4, 48⟩,
  ⟨639, 33, 4, 6, 74⟩,
  ⟨639, 34, 4, 6, 74⟩,
  ⟨639, 36, 4, 6, 74⟩,
  ⟨639, 37, 4, 8, 96⟩,
  ⟨639, 40, 4, 6, 74⟩,
  ⟨639, 41, 4, 8, 96⟩,
  ⟨639, 42, 4, 8, 96⟩,
  ⟨639, 64, 4, 4, 48⟩,
  ⟨639, 66, 4, 6, 74⟩,
  ⟨639, 68, 4, 6, 74⟩,
  ⟨639, 72, 4, 6, 74⟩,
  ⟨639, 74, 4, 8, 96⟩,
  ⟨639, 80, 4, 6, 74⟩,
  ⟨639, 82, 4, 8, 96⟩,
  ⟨639, 84, 4, 8, 96⟩,
  ⟨639, 512, 4, 4, 48⟩,
  ⟨639, 513, 4, 6, 74⟩,
  ⟨639, 514, 4, 6, 74⟩,
  ⟨639, 516, 4, 6, 74⟩,
  ⟨639, 517, 4, 8, 96⟩,
  ⟨639, 520, 4, 6, 74⟩,
  ⟨639, 521, 4, 8, 96⟩,
  ⟨639, 522, 4, 8, 96⟩,
  ⟨639, 528, 4, 6, 74⟩,
  ⟨639, 529, 4, 8, 96⟩,
  ⟨639, 530, 4, 8, 96⟩,
  ⟨639, 532, 4, 8, 96⟩,
  ⟨639, 533, 4, 10, 114⟩,
  ⟨639, 544, 4, 6, 74⟩,
  ⟨639, 545, 4, 8, 96⟩,
  ⟨639, 546, 4, 8, 96⟩,
  ⟨639, 548, 4, 8, 96⟩,
  ⟨639, 549, 4, 10, 114⟩,
  ⟨639, 552, 4, 8, 96⟩,
  ⟨639, 553, 4, 10, 114⟩,
  ⟨639, 554, 4, 10, 114⟩,
  ⟨639, 576, 4, 6, 74⟩,
  ⟨639, 578, 4, 8, 96⟩,
  ⟨639, 580, 4, 8, 96⟩,
  ⟨639, 584, 4, 8, 96⟩,
  ⟨639, 586, 4, 10, 114⟩,
  ⟨639, 592, 4, 8, 96⟩,
  ⟨639, 594, 4, 10, 114⟩,
  ⟨639, 596, 4, 10, 114⟩,
  ⟨640, 128, 10, 10, 20⟩,
  ⟨640, 512, 10, 10, 20⟩,
  ⟨640, 640, 0, 12, 24⟩,
  ⟨641, 1, 10, 8, 28⟩,
  ⟨641, 128, 10, 10, 30⟩,
  ⟨641, 129, 10, 10, 40⟩,
  ⟨641, 512, 10, 10, 30⟩,
  ⟨641, 513, 10, 10, 40⟩,
  ⟨641, 640, 8, 12, 40⟩,
  ⟨641, 641, 0, 12, 36⟩,
  ⟨642, 2, 10, 8, 28⟩,
  ⟨642, 128, 10, 10, 30⟩,
  ⟨642, 130, 10, 10, 40⟩,
  ⟨642, 512, 10, 10, 30⟩,
  ⟨642, 514, 10, 10, 40⟩,
  ⟨642, 640, 8, 12, 40⟩,
  ⟨642, 642, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange639Keys : erdos1011PriceS10A6L7EdgeRange639Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange639Domain 639 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange639Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange639Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange639 {R J : Nat}
    (hR : 639 ≤ R ∧ R < 643) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange639Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange639Keys erdos1011PriceS10A6L7EdgeRange639Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange639
