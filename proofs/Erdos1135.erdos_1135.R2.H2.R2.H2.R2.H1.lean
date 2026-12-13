import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R2.H1
  decide +kernel
