import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange721Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange721Table : List Erdos1011PriceWitness := [
  ⟨721, 1, 8, 8, 46⟩,
  ⟨721, 16, 8, 8, 46⟩,
  ⟨721, 64, 8, 8, 46⟩,
  ⟨721, 65, 8, 10, 72⟩,
  ⟨721, 80, 8, 10, 72⟩,
  ⟨721, 128, 8, 8, 46⟩,
  ⟨721, 129, 8, 10, 72⟩,
  ⟨721, 144, 8, 10, 72⟩,
  ⟨721, 192, 8, 10, 72⟩,
  ⟨721, 193, 8, 10, 86⟩,
  ⟨721, 208, 8, 10, 86⟩,
  ⟨721, 512, 8, 8, 46⟩,
  ⟨721, 513, 8, 10, 72⟩,
  ⟨721, 528, 8, 10, 72⟩,
  ⟨721, 576, 8, 10, 72⟩,
  ⟨721, 577, 8, 10, 86⟩,
  ⟨721, 592, 8, 10, 86⟩,
  ⟨721, 640, 8, 10, 72⟩,
  ⟨721, 641, 8, 10, 86⟩,
  ⟨721, 656, 8, 10, 86⟩,
  ⟨721, 704, 6, 12, 82⟩,
  ⟨721, 705, 6, 12, 82⟩,
  ⟨721, 720, 6, 12, 82⟩,
  ⟨722, 2, 10, 6, 48⟩,
  ⟨722, 16, 10, 6, 48⟩,
  ⟨722, 18, 8, 8, 76⟩,
  ⟨722, 64, 8, 10, 50⟩,
  ⟨722, 66, 8, 10, 76⟩,
  ⟨722, 80, 8, 10, 76⟩,
  ⟨722, 82, 8, 10, 86⟩,
  ⟨722, 128, 8, 10, 50⟩,
  ⟨722, 130, 8, 10, 76⟩,
  ⟨722, 144, 8, 10, 76⟩,
  ⟨722, 146, 8, 10, 86⟩,
  ⟨722, 192, 8, 10, 76⟩,
  ⟨722, 194, 8, 10, 88⟩,
  ⟨722, 208, 8, 10, 88⟩,
  ⟨722, 210, 8, 12, 84⟩,
  ⟨722, 512, 8, 10, 50⟩,
  ⟨722, 514, 8, 10, 76⟩,
  ⟨722, 528, 8, 10, 76⟩,
  ⟨722, 530, 8, 10, 86⟩,
  ⟨722, 576, 8, 10, 76⟩,
  ⟨722, 578, 8, 10, 88⟩,
  ⟨722, 592, 8, 10, 88⟩,
  ⟨722, 594, 8, 12, 84⟩,
  ⟨722, 640, 8, 10, 76⟩,
  ⟨722, 642, 8, 10, 88⟩,
  ⟨722, 656, 8, 10, 88⟩,
  ⟨722, 658, 8, 12, 84⟩,
  ⟨722, 704, 6, 12, 80⟩,
  ⟨722, 706, 4, 12, 80⟩,
  ⟨722, 720, 4, 12, 80⟩,
  ⟨722, 722, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange721Keys : erdos1011PriceS10A7L5EdgeRange721Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange721Domain 721 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange721Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange721Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange721 {R J : Nat}
    (hR : 721 ≤ R ∧ R < 723) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange721Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange721Keys erdos1011PriceS10A7L5EdgeRange721Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange721
